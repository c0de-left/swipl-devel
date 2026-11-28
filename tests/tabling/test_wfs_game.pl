/*  Part of SWI-Prolog

    Author:        Forest Gregg
    E-mail:        -
    WWW:           http://www.swi-prolog.org
    Copyright (c)  2026, the author
    All rights reserved.

    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions
    are met:

    1. Redistributions of source code must retain the above copyright
       notice, this list of conditions and the following disclaimer.

    2. Redistributions in binary form must reproduce the above copyright
       notice, this list of conditions and the following disclaimer in
       the documentation and/or other materials provided with the
       distribution.

    THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
    "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
    LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS
    FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE
    COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT,
    INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,
    BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
    LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
    CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
    LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN
    ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
    POSSIBILITY OF SUCH DAMAGE.
*/

:- module(test_wfs_game,
          [ test_wfs_game/0
          ]).
:- use_module(library(plunit)).
:- use_module(library(lists)).

/** <module> The game of moves under the well-founded semantics

w(X) is true where X has a move to a position that loses.  Each case
is the smallest graph a random search found where the answers were
wrong (or the system crashed), against the well-founded model computed
by the alternating fixpoint.

  - wfs_crash: an answer removed in simplification was pruned from the
    trie while a worklist's delay buffer still pointed at it.
  - premature_false: an answer removed before its component completed
    was propagated as false, though another derivation was to come.
  - deferred_false: as above, in a component that had no negation of
    its own to make it simplify at completion.
  - negation_of_true: a conditional answer delaying on tnot(G) added
    after G became unconditional was never simplified.
  - residual_instance: answer completion read a positive condition on
    an answer of a more general table as a condition on any answer.
  - residual_table, and its subsumptive twin: a bound call read first,
    then the open call.  Answer completion read a positive condition
    from a table that did not yet hold its answer (the bound call's,
    not yet given its answers), and took it as false.
  - stale_table: after a change, answer completion read a positive
    condition from a table the change made invalid, which still held
    the answer as it was before.
  - consumer_merge: a call answered by subsumption from an incomplete
    more general table did not join its component, so completed first,
    and its worklist was gone when an answer came; nor did it depend
    on the table for incremental tabling, so kept stale answers after
    a change.

Each answer is given with its truth: t (true) or u (undefined).
*/

test_wfs_game :-
    run_tests([ wfs_game
              ]).

:- begin_tests(wfs_game).

:- dynamic e/2 as incremental.
:- table w/1 as incremental.
:- table (r/1, d/2) as incremental.

w(X) :- e(X,Y), tnot(w(Y)).

d(X, [Y]) :- e(X,Y), tnot(r(Y)).
r(X) :- d(X, _).

:- table (sd/2, sr/1) as (subsumptive, incremental).

sd(X, [Y]) :- e(X,Y), tnot(sr(Y)).
sr(X) :- sd(X, _).

:- dynamic([stance/3, premise/3, withdrawn/1], [incremental(true)]).
:- table (whole/2, says/2, stands/2, lacks/1) as (subsumptive, incremental).

whole(Q, V) :- says(Q, V).
says(Q, V) :- stance(S, Q, V), \+ withdrawn(S), tnot(lacks(S)).
stands(Q, V) :- says(Q, V).
lacks(S) :- premise(S, Q, V), tnot(stands(Q, V)).

edges(Edges) :-
    abolish_all_tables,
    retractall(e(_,_)),
    forall(member(X-Y, Edges), assertz(e(X,Y))).

truth(Goal, Template, Answers) :-
    findall(Template-T,
            ( call_delays(Goal, D), ( D == true -> T = t ; T = u ) ),
            Answers0),
    msort(Answers0, Answers).

test(wfs_crash, Ws == [n0-t, n2-t, n5-u, n7-u, n8-u, n9-u]) :-
    edges([n5-n8, n7-n9, n4-n2, n9-n5, n2-n7, n2-n0, n2-n3, n8-n9, n0-n6, n6-n2]),
    truth(w(X), X, Ws).
test(premature_false, Ws == [n0-u, n1-u, n2-u, n4-u, n5-u, n6-u, n8-t]) :-
    edges([n8-n2, n4-n8, n8-n5, n0-n1, n6-n0, n5-n6, n1-n4, n2-n2, n8-n7, n4-n5]),
    truth(w(X), X, Ws).
test(deferred_false, Ws == [n2-t, n4-t, n6-u]) :-
    edges([n4-n6, n7-n4, n10-n2, n2-n7, n4-n2, n4-n5, n6-n6]),
    truth(w(X), X, Ws).
test(negation_of_true, Ds == [(n3-n4)-u, (n3-n6)-t, (n3-n8)-t, (n4-n4)-u]) :-
    edges([n3-n8, n8-n3, n3-n6, n3-n4, n4-n4]),
    truth(d(X, [Y]), X-Y, Ds).
test(residual_instance, Ds == [(n1-n3)-t, (n1-n6)-u, (n4-n6)-u, (n6-n8)-u,
                               (n7-n4)-u, (n8-n9)-u, (n9-n7)-u]) :-
    edges([n1-n8, n8-n1]),
    forall(call_delays(r(_), _), true),
    retract(e(n1,n8)), retract(e(n8,n1)),
    forall(member(X0-Y0, [n1-n3, n1-n6, n4-n6, n6-n8, n7-n4, n8-n9, n9-n1, n9-n7]),
           assertz(e(X0,Y0))),
    truth(d(X, [Y]), X-Y, Ds).
test(residual_table, Ds == [(n1-n9)-u, (n4-n5)-u, (n4-n6)-t, (n5-n1)-u, (n7-n8)-t, (n9-n5)-u]) :-
    edges([n5-n1, n4-n6, n4-n7, n8-n4, n9-n5, n7-n8, n4-n5, n1-n9, n1-n4]),
    forall(call_delays(d(n5, [_]), _), true),
    truth(d(X, [Y]), X-Y, Ds).
test(residual_table_subsumptive, Ds == [(n1-n9)-u, (n4-n5)-u, (n4-n6)-t, (n5-n1)-u, (n7-n8)-t, (n9-n5)-u]) :-
    edges([n5-n1, n4-n6, n4-n7, n8-n4, n9-n5, n7-n8, n4-n5, n1-n9, n1-n4]),
    forall(call_delays(sd(n5, [_]), _), true),
    truth(sd(X, [Y]), X-Y, Ds).
test(stale_table, Ds == [(n0-n1)-u, (n1-n3)-u, (n1-n4)-u, (n2-n0)-u, (n2-n6)-t, (n3-n3)-u, (n4-n4)-u]) :-
    edges([n6-n6]),
    forall(call_delays(d(_, [_]), _), true),
    retract(e(n6,n6)),
    forall(member(X0-Y0, [n1-n2, n1-n3, n2-n2]), assertz(e(X0,Y0))),
    forall(call_delays(d(n1, [_]), _), true),
    retract(e(n1,n2)), retract(e(n2,n2)),
    forall(member(X1-Y1, [n0-n1, n1-n4, n2-n0, n2-n6, n3-n3, n4-n2, n4-n4]), assertz(e(X1,Y1))),
    truth(d(X, [Y]), X-Y, Ds).
test(consumer_merge, [Before, After] == [[ends-jan, holds-true], []]) :-
    abolish_all_tables,
    retractall(stance(_,_,_)), retractall(premise(_,_,_)), retractall(withdrawn(_)),
    assertz(stance(s1, holds, true)), assertz(stance(s2, ends, jan)),
    assertz(premise(s2, holds, true)),
    findall(Q-V, whole(Q, V), B0), msort(B0, Before),
    assertz(withdrawn(s1)),
    findall(Q-V, whole(Q, V), A0), msort(A0, After).

:- end_tests(wfs_game).
