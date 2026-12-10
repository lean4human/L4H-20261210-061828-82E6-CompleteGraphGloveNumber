# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The complete-graph glove number (Byrne, Sherwood and Wilmarth, Conjecture 2)

## Original statement

    Let $K_n$ be the complete graph on $n$ players. A handshake sequence executes each unordered pair of distinct players exactly once. A physical glove has two opposite sides. Each side starts with an empty set of contamination labels, and a label identifies a player.
    
    In a move with one oriented glove side chosen, one player touches that side and the other touches its opposite side. In a move with two distinct oriented sides chosen, each player touches their chosen inside side, and the two opposite sides each acquire the union of their pre-move label sets. Every side directly touched by a player gains that player's label. All updates use the pre-move labels, and every other side retains its labels. A move is clean if, before the move, every side a player directly touches carries only labels belonging to that player. A sequence is clean if every move is clean.
    
    Let $\mathrm{gl}(K_n)$ be the minimum number of distinct physical gloves used in a clean sequence. Prove that for every positive integer $n$,
    $$
    \mathrm{gl}(K_n)=n-1.
    $$

## Source or original work

    John Byrne, Colby Sherwood and Brian Wilmarth, Clean handshake sequences, arXiv:2610.17602v2 (2026), §4, Conjecture 2, p. 14.

## Definitions and assumptions

    The order $n$ is a positive integer. The prescribed graph is the finite undirected simple complete graph on $n$ players. Gloves are reversible and either hand can wear them. Every side starts with an empty label set.
