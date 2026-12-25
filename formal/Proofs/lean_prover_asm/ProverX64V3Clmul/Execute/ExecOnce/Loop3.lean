module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps4

/-!
# `execute_once` (x86-64): the hint map's loop, composed (134 to 231)

From `hloop` (`PHm`, the events' buffer of capacity `h`), the run reaches `p231` (`P231`: every
entry's event, `planNew`'s `at`, the chunks' buffer) or an allocation failure's stop
(`handle_error` after `malloc(56 ⌈h / 1024⌉)`):

- `loop_grp`: from `grp` after `t` entries, the groups without a full slot passed, a bucket at
  `bkt` with the same `t` (well-founded on `N - 16 G`, the control bytes left);
- `loop_item`: from `item` after `t` entries, the end (well-founded on `h - t`, the entries left):
  `item` to `bkt` (or through `grp`), `bkt` to `put`, `put` back to `item` at `t + 1` or to `mr2`;
- `hm_loop`: from `hloop`, through `grp0` (`h ≠ 0`) or straight to `p231` (`h = 0`).

The hypotheses are the steps': `Entry`, `Entry1` (the ops' length `nc` below `2^62`), `Entry2` (the
map's control bytes and buckets, `ExecOnce.Inv2`), `MallocSpec`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Statement (AtAllocFailure)

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-- **The groups without a full slot**: from `grp` after `t` entries, a bucket at `bkt`, `t` the
same. -/
theorem loop_grp (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) :
    ∀ (m : Nat) {t G : Nat} {g : Nat → BitVec 64} {st : MachineState}, N - 16 * G = m →
      AtC k c grp (PGrp c nc hs ctrl N t G) g st →
      Eventually (step1 Host.exe)
        (fun st' ↦ ∃ G' b g', AtC k c bkt (PBkt c nc hs ctrl N t G' b) g' st') st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t G g st hm hA
    have hnext := hA.p.2.2
    exact (grp_step hp he he2 hA).bind fun st' h => h.elim
      (fun ⟨g', hA'⟩ => ih (N - 16 * (G + 1)) (by omega) rfl hA')
      (fun ⟨b, g', hA'⟩ => .done _ ⟨G + 1, b, g', hA'⟩)

/-- **The loop from `item`**: after `t` entries, to `p231` or an allocation failure's stop. -/
theorem loop_item (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length)
    (he2 : Entry2 c nc hs ctrl N) (hmal : MallocSpec c.rt c.S) :
    ∀ (n : Nat) {t G j0 : Nat} {g : Nat → BitVec 64} {st : MachineState}, hs.length - t = n →
      AtC k c item (PItem c nc hs ctrl N t G j0) g st →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c p231 (P231 c nc hs ctrl N) g' st') ∨
        AtAllocFailure st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t G j0 g st hn hA
    have hbp : ∀ {G b : Nat} {g : Nat → BitVec 64} {st : MachineState},
        AtC k c bkt (PBkt c nc hs ctrl N t G b) g st →
        Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c p231 (P231 c nc hs ctrl N) g' st') ∨
          AtAllocFailure st') st := fun {G b g st} hB => by
      have htl := hB.p.2.2.1
      exact (bkt_step hp he he1 he2 hB).bind fun st1 ⟨g1, hP⟩ =>
        (put_step hp he he2 hmal hP).bind fun st2 h => h.elim
          (fun ⟨g2, hI⟩ => ih (hs.length - (t + 1)) (by omega) rfl hI)
          (fun ⟨g2, hM⟩ => mr2_step hp he hM)
    exact (item_step hp he he2 hA).bind fun st1 h => h.elim
      (fun ⟨b, g1, hB⟩ => hbp hB)
      (fun ⟨g1, hG⟩ => (loop_grp hp he he2 _ rfl hG).bind fun st2 ⟨G', b, g2, hB⟩ => hbp hB)

/-- **The hint map's loop**, from `hloop` to `p231` or an allocation failure's stop. -/
theorem hm_loop (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length)
    (he2 : Entry2 c nc hs ctrl N) (hmal : MallocSpec c.rt c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c hloop (PHm c nc hs.length) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c p231 (P231 c nc hs ctrl N) g' st') ∨
      AtAllocFailure st') st :=
  (hloop_step hp he he2 hA).bind fun st1 h => h.elim
    (fun ⟨g1, hG⟩ => (grp0_step hp he he2 hG).bind fun st2 ⟨g2, hI⟩ =>
      loop_item hp he he1 he2 hmal _ rfl hI)
    (fun hP => .done _ (.inl hP))

end

end ProverX64V3Clmul.Execute.ExecOnce
