module

public import ProverAsm.Commit.X64.Keep.SegArriveRep
import ProverAsm.Heavy

/-!
# After the first `lock xadd`: the claim's place, and a return of `complete` in some memory

The next boundary must not say that the nodes and the counters are as at a call's entry. It keeps two facts of the
moment right after the `lock xadd`, and this file proves them.

- `arrive_place`: after the claimed block's three steps, the claim holds its task at the place that `runAbsorb` gives.
- `XaddCall.back`: each return of `complete` with the call's registers is a return in the call's contract, in some
  memory `dF`. `dF` is the memory after the `lock xadd` with the rest of the model's steps of the block done on it
  (`heldRun`), so it is the same off the nodes and the counters. `arrive_rest`: it represents `complete`'s result.
- `XaddCall.keptRet`: so a return is at `absorb`'s epilogue in `dF` (`RetIn`), and the run up to here unmapped only
  bytes of the runtime.

The caller's epilogue reads its own frame. So the second fact, for `dF`, says what the epilogue needs in each memory
with the same stack. No machine run gets to `dF`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The model's steps -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}

/-- The steps on memory keep each byte mapped. -/
theorem heldRun_kept : ∀ (n : Nat) (pc : AbsorbPc) (d : DataMem), Kept d (heldRun cx base uptr N cut n pc d).1
  | 0, _, d => kept_refl d
  | n + 1, pc, d => kept_trans (kept_memStep pc d)
      (heldRun_kept n (memStep cx base uptr N cut pc d).2 (memStep cx base uptr N cut pc d).1)

theorem heldRun_add : ∀ (k n : Nat) (pc : AbsorbPc) (d : DataMem), heldRun cx base uptr N cut (k + n) pc d =
    heldRun cx base uptr N cut n (heldRun cx base uptr N cut k pc d).2 (heldRun cx base uptr N cut k pc d).1
  | 0, n, pc, d => by rw [Nat.zero_add]; rfl
  | k + 1, n, pc, d => by
    rw [Nat.succ_add]
    exact heldRun_add k n (memStep cx base uptr N cut pc d).2 (memStep cx base uptr N cut pc d).1

theorem runAbsorb_add {π : KeccakState → KeccakState} : ∀ (k n : Nat) (pc : AbsorbPc) (st : Builder),
    runAbsorb π (k + n) pc st = runAbsorb π n (runAbsorb π k pc st).2 (runAbsorb π k pc st).1
  | 0, n, pc, st => by rw [Nat.zero_add]; rfl
  | k + 1, n, pc, st => by
    rw [Nat.succ_add]
    exact runAbsorb_add k n (absorbStep π pc st).2 (absorbStep π pc st).1

/-- The place after `n` steps on memory is the claim's place in the model after its `n` steps. -/
theorem heldRun_loc (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) :
    ∀ (n : Nat) {pc : AbsorbPc} {M : DataMem} {s : DataMem × (Claim → MLoc)},
      samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
        (merkleHeap p) M s → s.2 c t = some pc →
      (runSteps (List.replicate n (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t))) s).2 c t =
        some (heldRun cx base uptr N cut n pc M).2
  | 0, _, _, _, _, hs => hs
  | n + 1, _, _, _, h, hs => by
    obtain ⟨h1, h2⟩ := samePRep_held hL hfa hw0 hw hc hcw h hs
    exact heldRun_loc hL hfa hw0 hw hc hcw n h1 h2

/-- The place after `n` steps on memory is the place after `n` steps of the claim alone (`rep_heldRun`). -/
theorem heldRun_place {d0 : DataMem} {first : Nat} {c : Claim} {t : Nat}
    (hL : Layout p base uptr N cut Arena Free) :
    ∀ (n : Nat) {pc : AbsorbPc} {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf},
      Rep cx p base uptr N cut d0 Arena Free first (d, ls) x → ls c t = some pc →
      (∀ c', c' ≠ c → ls c' t = none) →
      (heldRun cx base uptr N cut n pc d).2 = (runAbsorb cx.π n pc x.1).2
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, pc, d, ls, x, hR, hc, hfree => by
    have hR' := sim_some (fa := fun _ ↦ 0#64) hL hR hc hfree
    have hx : x.2 t = pc := (hR.2.2.2.2.1.1 c t pc hc).2.1
    have e : liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ 0#64) c t) (d, ls) =
        ((memStep cx base uptr N cut pc d).1,
          fun c' ↦ if c' = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c') := by
      simp [liftStep, cstep, hc]
    rw [e] at hR'
    have hl := (hR'.2.2.2.2.1.1 c t (memStep cx base uptr N cut pc d).2 (by simp [setAt])).2.1
    have e3 : (memStep cx base uptr N cut pc d).2 = (absorbStep cx.π pc x.1).2 := by
      rw [← hl, ← hx]
      show upd x.2 t (absorbStep cx.π (x.2 t) x.1).2 t = _
      exact ite_eq_left rfl
    have e4 : (cx.advStep t x).1 = (absorbStep cx.π pc x.1).1 := by rw [← hx]; rfl
    have hc1 : (if c = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c) t =
        some (memStep cx base uptr N cut pc d).2 := by
      rw [ite_eq_left rfl]; unfold setAt; exact ite_eq_left rfl
    have hf1 : ∀ c', c' ≠ c →
        (if c' = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c') t = none :=
      fun c' h ↦ by rw [ite_eq_right h]; exact hfree c' h
    have h1 := heldRun_place hL n (pc := (memStep cx base uptr N cut pc d).2) hR' hc1 hf1
    refine Eq.trans h1 ?_
    show (runAbsorb cx.π n (memStep cx base uptr N cut pc d).2 (cx.advStep t x).1).2 =
      (runAbsorb cx.π n (absorbStep cx.π pc x.1).2 (absorbStep cx.π pc x.1).1).2
    rw [e3, e4]

/-- A step of the task `t` changes no other task's place. -/
theorem cstep_other {fa : DataMem → BitVec 64} (c : Claim) {t t' : Nat} (ht : t' ≠ t) (s : DataMem × MLoc) :
    (cstep cx p base uptr N cut Arena fa c t s).2 t' = s.2 t' := by
  unfold cstep
  split
  · exact setAt_ne _ _ ht
  · split
    · rfl
    · exact setAt_ne _ _ ht

/-- Nor do `n` steps of the claim. -/
theorem runSteps_other {fa : DataMem → BitVec 64} (c : Claim) {t t' : Nat} (ht : t' ≠ t) :
    ∀ (n : Nat) (s : DataMem × (Claim → MLoc)),
      (runSteps (List.replicate n (liftStep c (cstep cx p base uptr N cut Arena fa c t))) s).2 c t' = s.2 c t'
  | 0, _ => rfl
  | n + 1, s => by
    refine (runSteps_other c ht n (liftStep c (cstep cx p base uptr N cut Arena fa c t) s)).trans ?_
    show (if c = c then (cstep cx p base uptr N cut Arena fa c t (s.1, s.2 c)).2 else s.2 c) t' = _
    rw [ite_eq_left rfl]
    exact cstep_other c ht (s.1, s.2 c)

/-- Nor does one step. -/
theorem liftStep_other {fa : DataMem → BitVec 64} (c : Claim) {t t' : Nat} (ht : t' ≠ t)
    (s : DataMem × (Claim → MLoc)) :
    (liftStep c (cstep cx p base uptr N cut Arena fa c t) s).2 c t' = s.2 c t' :=
  runSteps_other c ht 1 s

/-- **The claim's place after the claimed block's first three steps** is the one that `runAbsorb` gives, from the
builder that memory represents at the call's entry. The premises are those of `samePRep_arrive`. -/
theorem arrive_place (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt)
    {s1 : DataMem × (Claim → MLoc)} {d1 : DataMem} {y : MerkleConf}
    (hRy : RepP cx p base uptr N cut d1 Arena Free first0 s1 y) (hy : AtStart (y.2 t)) {M2 : DataMem}
    (h2 : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M2 (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s1))
    {d0 Me : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hRx : RepP cx p base uptr N cut d0 Arena Free 0 (Me, ls) x) (hx : AtStart (x.2 t))
    (hrx : RepMem base uptr N cut d0 Me x.1)
    (hMe : ∀ q, InBuilder base uptr N cut q → M2.get? q = Me.get? q) :
    (runSteps (List.replicate 3 (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t)))
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s1)).2 c t =
      some (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).2 := by
  have hF := free_of_inv h2.1.1
  obtain ⟨-, hs, -⟩ := claimed_step hL hF hfa hc hRy hy
  obtain ⟨E, hE, hEs, hEf⟩ : ∃ E : DataMem × (Claim → MLoc), Rep cx p base uptr N cut d0 Arena Free 0 E
        (x.1, upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) ∧
      E.2 (blockClaim t) t = some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) ∧
      ∀ c', c' ≠ blockClaim t → E.2 c' t = none :=
    ⟨_, claimed_step (c := blockClaim t) (first := 0) hL hF hfa
      (by rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _) hRx hx⟩
  have hEr : RepMem base uptr N cut d0 E.1 x.1 := hE.1
  have hag : ∀ q, InBuilder base uptr N cut q → M2.get? q = E.1.get? q := fun q hq ↦
    (hMe q hq).trans (hEr.builder_eq hrx hq).symm
  refine (heldRun_loc hL hfa hw0 hw hc hcw 3 h2 hs).trans (congrArg some ?_)
  have hpl := heldRun_place (c := blockClaim t) hL 3 (d := E.1) (ls := E.2) hE hEs hEf
  exact (heldRun_agree (cx := cx) (X := InBuilder base uptr N cut) (fun _ h ↦ h) 3 _ hag).1.trans hpl

/-- **The rest of the block's steps on memory.** Memory `M3` represents the builder after three steps of the claimed
block. Then `M3` after `n` more steps, from the claim's place, represents the builder after `3 + n` steps, and the
counters there are below `2^64`. The count `n` is a variable, so that no proof compares a large number of steps. -/
theorem arrive_target (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {t : Nat} {d0 Me : DataMem}
    {ls : Claim → MLoc} {x : MerkleConf} (hRx : RepP cx p base uptr N cut d0 Arena Free 0 (Me, ls) x)
    (hx : AtStart (x.2 t)) {M3 : DataMem}
    (hr3 : RepMem base uptr N cut d0 M3 (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1) (n : Nat) :
    RepMem base uptr N cut d0
        (heldRun cx base uptr N cut n (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).2 M3).1
        (runAbsorb cx.π (3 + n) (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 ∧
      ∀ j u, (runAbsorb cx.π (3 + n) (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1.units j u < 2 ^ 64 := by
  obtain ⟨E, hE, hEs, hEf⟩ : ∃ E : DataMem × (Claim → MLoc), Rep cx p base uptr N cut d0 Arena Free 0 E
        (x.1, upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) ∧
      E.2 (blockClaim t) t = some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) ∧
      ∀ c', c' ≠ blockClaim t → E.2 c' t = none :=
    ⟨_, claimed_step (c := blockClaim t) (first := 0) hL hF hfa
      (by rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _) hRx hx⟩
  obtain ⟨ls3, x3, hR3, e3⟩ := rep_heldRun (c := blockClaim t) hL 3 (d := E.1) (ls := E.2) hE hEs hEf
  have h3 : RepMem base uptr N cut d0
      (heldRun cx base uptr N cut 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) E.1).1
      (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := by
    have e3 : x3.1 = (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := e3
    rw [← e3]; exact hR3.1
  have hpl : (heldRun cx base uptr N cut 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) E.1).2 =
      (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).2 := by
    have h := heldRun_place (c := blockClaim t) hL 3 (d := E.1) (ls := E.2) hE hEs hEf
    exact h
  obtain ⟨ls4, x4, hR4, e4⟩ := rep_heldRun (c := blockClaim t) hL (3 + n) (d := E.1) (ls := E.2) hE hEs hEf
  have e4 : x4.1 = (runAbsorb cx.π (3 + n) (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := e4
  have h4 := hR4.1
  dsimp only at h4
  rw [e4] at h4
  have hsplit : heldRun cx base uptr N cut (3 + n) (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) E.1 =
      heldRun cx base uptr N cut n (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).2
        (heldRun cx base uptr N cut 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) E.1).1 :=
    (heldRun_add 3 n _ _).trans (by rw [hpl])
  rw [hsplit] at h4
  refine ⟨repMem_congr h4 fun q hq ↦ (heldRun_agree (cx := cx) (X := InBuilder base uptr N cut) (fun _ h ↦ h) n _
    fun q' hq' ↦ hr3.builder_eq h3 hq').2 q hq, fun j u ↦ ?_⟩
  obtain ⟨-, -, -, -, -, B0, C, B, φ, hrun⟩ := hR4
  rw [← e4]
  exact units_lt_of_run hrun j u

/-- A byte of a node or a counter that is mapped stays mapped when the builder grows: a written node's bytes and a
counter's are values, and an unwritten node's are the start's in both memories. -/
theorem repMem_mapped {d0 d d' : DataMem} {st st' : Builder} (h : RepMem base uptr N cut d0 d st)
    (h' : RepMem base uptr N cut d0 d' st') (hg : Builder.Grows st st') {q : BitVec 64}
    (hq : InBuilder base uptr N cut q) (hm : (d.get? q).isSome) : (d'.get? q).isSome := by
  rcases hq with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · rw [ProverAsm.Runtime.eq_add_of_inRange hr] at hm ⊢
    rw [h'.nodes_eq j i hin _ hr]
    cases hv' : st'.nodes j i with
    | some v => rfl
    | none =>
      rw [h.nodes_eq j i hin _ hr] at hm
      cases hv : st.nodes j i with
      | none => rw [hv] at hm; exact hm
      | some v =>
        have h1 : (st'.nodes j i).isSome := hg j i (show (st.nodes j i).isSome by rw [hv]; rfl)
        rw [hv'] at h1
        cases h1
  · rw [ProverAsm.Runtime.eq_add_of_inRange hr, h'.units_eq j u hin _ hr]
    rfl

end

/-! ## A return of `complete` -/

section
open ProverAsm.Commit.X64.Complete

/-- A counter's byte is a byte of the builder's. -/
theorem ctr_inBuilder [Kraken.Labels] {c : Call} (hp : PreC c) {uptr : Nat → BitVec 64}
    (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j) {a : BitVec 64} (h : c.Ctr a) :
    InBuilder c.np uptr c.N c.cut a := by
  obtain ⟨j, hj, hr⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
  have hlen : c.ups.length = Nat.log2 c.N + 1 := hlen
  have hmem : (c.ups.getD j 0, 8 * unitCount c.st j) ∈ c.rs := by
    rw [Call.rs_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
  have hnw : NoWrap (c.ups.getD j 0) (8 * unitCount c.st j) := (hp.offStack hmem).1
  unfold NoWrap at hnw
  have e : unitCount c.st j = (c.N >>> j + unitSize - 1) / unitSize := rfl
  rw [NativeRustcX64.Sym.inRange_iff hnw] at hr
  have hu : (a.toNat - (c.ups.getD j 0).toNat) / 8 < unitCount c.st j := by omega
  refine .inr ⟨j, (a.toNat - (c.ups.getD j 0).toNat) / 8, ⟨by omega, by rw [← e]; exact hu⟩, ?_⟩
  unfold unitAddr
  rw [← hups j hj, NativeRustcX64.Sym.inRange_iff (by rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A return of `complete` from memory that represents its result**: with the call's registers, and memory as at the
entry off the call's stack, the nodes and the counters, it is a return in the call's contract. -/
theorem done_of_rep [Host] {c : Call} (hp : PreC c) {uptr : Nat → BitVec 64}
    (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j) {d0 : DataMem} {s : MachineState}
    (hr0 : RepMem c.np uptr c.N c.cut d0 c.m0.dmem c.st) (hr : RepMem c.np uptr c.N c.cut d0 s.data.dmem c.target)
    (hu : ∀ j u, c.target.units j u < 2 ^ 64) (hg : Builder.Grows c.st c.target)
    (hout : ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder c.np uptr c.N c.cut a → s.data.dmem.get? a = c.m0.dmem.get? a)
    (hpc : s.pc = retOf c.m0) (hrsp : rspOf s.data = rspOf c.m0 + 8#64) (hsv : Saved c.m0 s.data)
    (hdf : s.data.df = false) : c.Done s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
  have hlen : c.ups.length = Nat.log2 c.N + 1 := hlen
  refine hp.done (stc := c.target) ⟨?_, fun j i v hcj hjl hiw hv ↦ ?_, fun j hj u hu' ↦ ?_⟩ (fun a ha ↦ ?_) rfl hpc hrsp
    hsv hdf
  · obtain ⟨nd, us, e⟩ := Builder.complete_with (π := keccakF1600) 64 c.st c.level c.first c.n
    exact ⟨nd, us, e⟩
  · -- a node of the result is in its slot
    intro k hk
    rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at hk
    have hb := hr.nodes_eq j i ⟨hcj, hjl, hiw⟩ k hk
    rw [hv] at hb
    dsimp only at hb
    rw [ProverAsm.Commit.X64.Absorb.nodeAddr_eq c.np hcj] at hb
    rw [hb, ProverAsm.Commit.X64.Absorb.site_digestBytes v hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact hk),
      Option.getD_some]
  · -- a counter
    have hin : InUnits c.N j u := ⟨by omega, hu'⟩
    refine ProverAsm.Bus.X64.usizeAt_of_wordAt (wordAt_of_digits (Nat.lt_of_lt_of_le (hu j u) (by decide))
      fun k hk ↦ ?_) (hu j u)
    rw [hups j hj]
    exact hr.units_eq j u hin k hk
  · -- a byte off the stack, the result's nodes and the counters
    by_cases hb : InBuilder c.np uptr c.N c.cut a
    · rcases hb with ⟨j, i, hin, hq⟩ | ⟨j, u, hin, hq⟩
      · rw [ProverAsm.Runtime.eq_add_of_inRange hq, hr.nodes_eq j i hin _ hq, hr0.nodes_eq j i hin _ hq]
        have hnone : c.target.nodes j i = none := by
          cases hv : c.target.nodes j i with
          | none => rfl
          | some v =>
            refine absurd (.inr (.inl ⟨j, i, ?_⟩)) ha
            have e : c.target.numLeaves = c.N ∧ c.target.cut = c.cut :=
              ⟨Builder.complete_numLeaves _ _ _ _ _, Builder.complete_cut _ _ _ _ _⟩
            refine ⟨by rw [e.2]; exact hin.1, by rw [e.1]; exact hin.2.1, ?_, by rw [hv]; rfl, ?_⟩
            · show i < c.target.numLeaves >>> j
              rw [e.1]; exact hin.2.2
            · rw [e.1, e.2, ← ProverAsm.Commit.X64.Absorb.nodeAddr_eq c.np hin.1]; exact hq
        have hnone0 : c.st.nodes j i = none := by
          cases hv : c.st.nodes j i with
          | none => rfl
          | some v =>
            have h1 : (c.target.nodes j i).isSome := hg j i (show (c.st.nodes j i).isSome by rw [hv]; rfl)
            rw [hnone] at h1
            cases h1
        rw [hnone, hnone0]
      · refine absurd (.inr (.inr ?_)) ha
        have hj : j < c.ups.length := by have := hin.1; omega
        have h1 := Call.ctr_byte (c := c) hj (u := u) hin.2 hq
        rw [hups j hj] at h1
        rw [ProverAsm.Runtime.eq_add_of_inRange hq]
        exact h1
    · exact hout a (fun h ↦ ha (.inl h)) hb

/-- **Right after the first `lock xadd`, each return of `complete` is one in the call's contract, in some memory.** The
memory `dF` represents the block's `absorb`, and is that of `s2` off the nodes and the counters. A state with the call's
return address, stack pointer and callee-saved registers, and with memory `dF`, is a return in the contract of `c`. -/
theorem XaddCall.back [Host] {kq Sc S0 : Nat} {m1 : MachineData} {b : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {first : Nat} {xs : List K} {Ret : MachineState → Prop} {c : Call} {s s2 : MachineState}
    (hx : XaddCall kq Sc S0 m1 b np up ups first xs Ret c s) (hC : Absorb.HashedOk b first xs)
    {uptr : Nat → BitVec 64} (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {N cut : Nat} {d0 : DataMem}
    (hr0 : RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt b first xs)) {B : Builder} {pc : AbsorbPc}
    (hX : XAt kq c B pc s2) {dF : DataMem} (hr : RepMem np uptr N cut d0 dF (Absorb.absorbSt b first xs))
    (hu : ∀ j u, (Absorb.absorbSt b first xs).units j u < 2 ^ 64) (hk : Kept s2.data.dmem dF)
    (hout : ∀ q, ¬ InBuilder np uptr N cut q → dF.get? q = s2.data.dmem.get? q) :
    Kept c.m0.dmem s2.data.dmem ∧ ∀ d2 : MachineData, rspOf d2 = rspOf c.m0 + 8#64 → d2.df = false →
      (∀ r, calleeSaved r = true → d2.regs.get64 r = c.m0.regs.get64 r) →
      c.Done ⟨{ d2 with dmem := dF }, retOf c.m0⟩ := by
  obtain ⟨g, hA, -⟩ := hX
  have hk0 : Kept c.m0.dmem s2.data.dmem := hA.kept
  obtain ⟨-, -, -, -, -, -, -, -, -, stc, -, -, hM, hF, -⟩ := hA.p
  have hF : SameOutside c.m0.dmem s2.data.dmem
    fun a ↦ scratch c.m0 c.S a ∨ NodeSlots c.np stc a ∨ c.Ctr a := hF
  refine ⟨hk0, fun d2 hrsp hdf hsv ↦ ?_⟩
  have hp := hx.pre
  have hN : c.N = N := (congrArg Builder.numLeaves hx.st_eq).trans hr0.numLeaves_eq
  have hcut : c.cut = cut := (congrArg Builder.cut hx.st_eq).trans hr0.cut_eq
  subst hN
  subst hcut
  have hnp := hx.np_eq
  subst hnp
  have ht : c.target = Absorb.absorbSt b first xs := by
    show Builder.complete keccakF1600 64 c.st c.level c.first c.n = _
    rw [hx.st_eq, hx.level_eq, hx.first_eq, hx.n_eq]
    exact (Absorb.absorb_hashed b first xs).symm
  have hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j := fun j hj ↦ by
    rw [hx.ups_eq] at hj ⊢
    rw [huptr j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hg : Builder.Grows c.st c.target := by
    rw [ht, hx.st_eq]
    show Builder.Grows (Absorb.hashedSt b first xs)
      (b.absorb keccakF1600 first (ProverAsm.Contract.Commit.Merkle.rowsOf b.leaves.rowBytes xs))
    rw [Absorb.absorb_hashed]
    exact hC.1
  refine done_of_rep hp hups (d0 := d0) (by rw [hx.st_eq]; exact hr0) (by rw [ht]; exact hr)
    (by rw [ht]; exact hu) hg (fun a ha hb ↦ (hout a hb).trans (hF a fun h ↦ ?_)) rfl hrsp
    ⟨hsv, kept_trans hk0 hk⟩ hdf
  rcases h with h | ⟨j, i, h1, h2, h3, -, h5⟩ | h
  · exact ha h
  · obtain ⟨nd, us, rfl⟩ := hM.1
    exact hb (.inl ⟨j, i, ⟨h1, h2, h3⟩, by rw [ProverAsm.Commit.X64.Absorb.nodeAddr_eq c.np h1]; exact h5⟩)
  · exact hb (ctr_inBuilder hp hups h)

/-- **`complete`'s return, in some memory.** The memory `dF` is `d` off the bytes `X`. A state with the return address
of the call `C`, its stack pointer after the return, its callee-saved registers and the memory `dF` has `Ret`. -/
def RetIn (Ret : MachineState → Prop) (C : Call) (X : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∃ dF : DataMem, (∀ q, ¬ X q → dF.get? q = d.get? q) ∧
    ∀ d2 : MachineData, rspOf d2 = rspOf C.m0 + 8#64 → d2.df = false →
      (∀ r, calleeSaved r = true → d2.regs.get64 r = C.m0.regs.get64 r) →
      Ret ⟨{ d2 with dmem := dF }, retOf C.m0⟩

/-- `RetIn` has a state: the entry's registers with the stack pointer after the return. -/
theorem RetIn.some {Ret : MachineState → Prop} {C : Call} {X : BitVec 64 → Prop} {d : DataMem} (h : RetIn Ret C X d)
    (hdf : C.m0.df = false) :
    ∃ s : MachineState, Ret s ∧ ∀ q, ¬ X q → s.data.dmem.get? q = d.get? q := by
  obtain ⟨dF, hq, hr⟩ := h
  refine ⟨_, hr { C.m0 with regs := C.m0.regs.set64 .rsp (rspOf C.m0 + 8#64) } ?_ hdf fun r hr' ↦ ?_, hq⟩
  · show (C.m0.regs.set64 .rsp (rspOf C.m0 + 8#64)).get64 .rsp = _
    exact get64_set64_self _ _ _
  · exact get64_set64_ne _ _ (by rintro rfl; cases hr')

end

/-- The block's steps after the first three are the rest of `complete`: `128` steps finish it, and more change nothing.
-/
theorem absorb_rest {cx : Ctx} (hπ : cx.π = keccakF1600) {b : Builder} {first : Nat} {xs : List K} {pc : AbsorbPc}
    (e3 : runAbsorb cx.π 3 pc b = runAbsorb keccakF1600 2 (.node 64 b.cut (first >>> b.cut)
      ((ProverAsm.Contract.Commit.Merkle.rowsOf b.leaves.rowBytes xs).length >>> b.cut)) (Absorb.hashedSt b first xs))
    {n : Nat} (hn : 128 ≤ n) : runAbsorb cx.π (3 + n) pc b = (Absorb.absorbSt b first xs, .done) := by
  rw [runAbsorb_add 3 n pc b, e3, hπ]
  refine (runAbsorb_add (π := keccakF1600) 2 n _ _).symm.trans ?_
  refine (runAbsorb_node keccakF1600 64 _ _ _ _ (2 + n) (by omega)).trans ?_
  exact congrArg (fun b' ↦ (b', AbsorbPc.done)) (Absorb.absorb_hashed b first xs).symm

/-- **A memory with the block's `absorb` done.** Memory `M3` represents the builder after three steps of the claimed
block. Some memory `dF` represents the builder after all of them. It is `M3` off the nodes and the counters, with each
byte of `M3` mapped. The statement has no count of steps. -/
theorem arrive_rest {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {Arena Free : BitVec 64 → Prop} {a : BitVec 64} (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {t : Nat} {d0 Me : DataMem}
    {ls : Claim → MLoc} {x : MerkleConf} (hRx : RepP cx p base uptr N cut d0 Arena Free 0 (Me, ls) x)
    (hx : AtStart (x.2 t)) (hπ : cx.π = keccakF1600) {first : Nat} {xs : List K}
    (e3 : runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1 =
      runAbsorb keccakF1600 2 (.node 64 x.1.cut (first >>> x.1.cut)
        ((ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut))
        (Absorb.hashedSt x.1 first xs)) {M3 : DataMem}
    (hr3 : RepMem base uptr N cut d0 M3 (runAbsorb keccakF1600 2 (.node 64 x.1.cut (first >>> x.1.cut)
      ((ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut))
      (Absorb.hashedSt x.1 first xs)).1) :
    ∃ dF : DataMem, RepMem base uptr N cut d0 dF (Absorb.absorbSt x.1 first xs) ∧
      (∀ j u, (Absorb.absorbSt x.1 first xs).units j u < 2 ^ 64) ∧ Kept M3 dF ∧
      ∀ q, ¬ InBuilder base uptr N cut q → dF.get? q = M3.get? q := by
  obtain ⟨n, hn⟩ : ∃ n, 128 ≤ n := ⟨128, Nat.le_refl _⟩
  rw [← e3] at hr3
  obtain ⟨h1, h2⟩ := arrive_target hL hF hfa hRx hx hr3 n
  rw [absorb_rest hπ e3 hn] at h1 h2
  exact ⟨_, h1, h2, heldRun_kept _ _ _, fun q hq ↦ heldRun_get _ _ _ hq⟩

/-- **What the next boundary keeps of the machine**, right after the first `lock xadd` in a call from `absorb` entered
at `m1`. Each byte that was data memory at `m1` and is not the runtime's is data memory. A return of `complete` is at
`absorb`'s epilogue, in the memory `dF`. -/
theorem XaddCall.keptRet [Host] {rt : Runtime} {S ka kq Sc S0 : Nat} {σ0 : RtState} {m1 : MachineData} {b : Builder}
    {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat}
    {xs : List K} {c : Complete.Call} {s s2 : MachineState}
    (hx : XaddCall kq Sc S0 m1 b np up ups first xs (fun s ↦ ∃ g', AtF ka m1 Absorb.fsz σ0 S (Xa m1 b np up ups fp)
      Absorb.cC (Absorb.PC rt S 4 σ0 m1 (Xa m1 b np up ups fp) (Xn m1 b np up ups) b np up ups fp done first xs) g' s
        (rtRel σ0.own)) c s)
    (h : AbsorbPreW rt S 4 σ0 b np up ups fp done first xs m1) (hC : Absorb.HashedOk b first xs)
    {g : Nat → BitVec 64} (hsh : Absorb.Shape b xs g) (hbk : Absorb.Block b first g) {uptr : Nat → BitVec 64}
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m1.dmem b) {B : Builder} {pc : AbsorbPc} (hX : XAt kq c B pc s2) {dF : DataMem}
    (hr : RepMem np uptr N cut d0 dF (Absorb.absorbSt b first xs))
    (hu : ∀ j u, (Absorb.absorbSt b first xs).units j u < 2 ^ 64) (hk : Kept s2.data.dmem dF)
    (hout : ∀ q, ¬ InBuilder np uptr N cut q → dF.get? q = s2.data.dmem.get? q) :
    KeptOff σ0.own m1.dmem s2.data.dmem ∧
      RetIn (fun s ↦ ∃ g', AtF ka m1 Absorb.fsz σ0 S (Xa m1 b np up ups fp) Absorb.cC
        (Absorb.PC rt S 4 σ0 m1 (Xa m1 b np up ups fp) (Xn m1 b np up ups) b np up ups fp done first xs) g' s
          (rtRel σ0.own)) c (InBuilder np uptr N cut) s2.data.dmem := by
  have hr0 := hx.repMem h hsh hbk hrep huptr
  obtain ⟨hk0, hb0⟩ := hx.back hC huptr hr0 hX hr hu hk hout
  have hret : RetIn (fun s ↦ ∃ g', AtF ka m1 Absorb.fsz σ0 S (Xa m1 b np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m1 (Xa m1 b np up ups fp) (Xn m1 b np up ups) b np up ups fp done first xs) g' s
        (rtRel σ0.own)) c (InBuilder np uptr N cut) s2.data.dmem :=
    ⟨dF, hout, fun d2 e1 e2 e4 ↦ hx.ret _ (hb0 d2 e1 e2 e4)⟩
  refine ⟨fun q ho hm ↦ ?_, hret⟩
  by_cases hq : InBuilder np uptr N cut q
  · -- a node or a counter: mapped at `complete`'s entry, and `complete` unmaps nothing
    exact hk0 q (repMem_mapped hrep hr0 (Absorb.grows_hashed hsh hbk (Absorb.apre_flags h).1) hq hm)
  · -- another byte: `absorb`'s facts at the return
    obtain ⟨s3, ⟨g', hr'⟩, he⟩ := hret.some hx.pre.df.df
    rw [← he q hq]
    exact hr'.kept.getRt ho hm

/-- **The first arrival's unit has a counter**: a block of `2 ^ b` rows inside the tree, its nodes at the cut `c ≤ b`,
climbed as `complete` climbs them. -/
theorem arrive_inUnits {H b c f : Nat} (hcb : c ≤ b) (hf : f + 2 ^ b ≤ 2 ^ H) :
    InUnits (2 ^ H) (c + Builder.climbHeight 4 (2 ^ b >>> c))
      ((f >>> c >>> Builder.climbHeight 4 (2 ^ b >>> c)) /
        min unitNodes (2 ^ H >>> (c + Builder.climbHeight 4 (2 ^ b >>> c)))) := by
  have hn : 2 ^ b >>> c = 2 ^ (b - c) := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_div hcb (by decide)]
  have hp := Nat.two_pow_pos b
  have hbH : b ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2 ^ b ≤ 2 ^ H by omega)
  have hh : Builder.climbHeight 4 (2 ^ b >>> c) ≤ b - c := by
    rcases Complete.climbHeight_le (2 ^ b >>> c) with e | e
    · refine Nat.le_trans e (Nat.le_of_eq ?_)
      rw [hn, Nat.log2_two_pow]
    · have := Nat.two_pow_pos (b - c)
      omega
  generalize Builder.climbHeight 4 (2 ^ b >>> c) = h at hh ⊢
  have hL : c + h ≤ H := by omega
  have hW : 2 ^ H >>> (c + h) = 2 ^ (H - (c + h)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div hL (by decide)]
  have hx : f >>> c >>> h < 2 ^ H >>> (c + h) := by
    rw [← Nat.shiftRight_add, hW, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel hL]
    omega
  refine ⟨by rw [Nat.log2_two_pow]; exact hL, ?_⟩
  generalize f >>> c >>> h = x at hx ⊢
  generalize 2 ^ H >>> (c + h) = W at hx ⊢
  have hu : unitNodes = 1024 := rfl
  have hs : unitSize = 1024 := rfl
  rw [hs]
  by_cases hw : W ≤ 1024
  · rw [show min unitNodes W = W by omega, Nat.div_eq_of_lt hx]
    omega
  · rw [show min unitNodes W = 1024 by omega]
    omega

/-- `arrive_inUnits` for `absorb`'s block. -/
theorem block_inUnits {b : Builder} {first H : Nat} {xs : List K} {g : Nat → BitVec 64} (hsh : Absorb.Shape b xs g)
    (hbk : Absorb.Block b first g) (hN : b.numLeaves = 2 ^ H) :
    let n := (ProverAsm.Contract.Commit.Merkle.rowsOf b.leaves.rowBytes xs).length >>> b.cut
    let L := b.cut + Builder.climbHeight 4 n
    InUnits (2 ^ H) L ((first >>> b.cut >>> Builder.climbHeight 4 n) / min unitNodes (2 ^ H >>> L)) := by
  intro n L
  have hlen : (ProverAsm.Contract.Commit.Merkle.rowsOf b.leaves.rowBytes xs).length = 2 ^ (g 25).toNat :=
    (Absorb.rows_length hsh).trans hbk.1
  have hfr : first + 2 ^ (g 25).toNat ≤ 2 ^ H := by
    have h1 := hbk.2.2.2.1
    rwa [hbk.1, hN] at h1
  have h1 := arrive_inUnits (Absorb.cut_le_block hsh hbk) hfr
  rw [← hlen] at h1
  exact h1

end

#guard_axioms heldRun_loc
#guard_axioms heldRun_place
#guard_axioms runSteps_other
#guard_axioms arrive_place
#guard_axioms arrive_target
#guard_axioms repMem_mapped
#guard_axioms done_of_rep
#guard_axioms XaddCall.back
#guard_axioms RetIn.some
#guard_axioms absorb_rest
#guard_axioms arrive_rest
#guard_axioms XaddCall.keptRet
#guard_axioms arrive_inUnits
#guard_axioms block_inUnits

end ProverAsm.Commit.X64.Keep
