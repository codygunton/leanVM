module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Ready
public import ProverAsm.Field.F192Lanes
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A table's state while its vectors are folded in place

- `Going`: the first `j` of the state's vectors hold the values `Y`, the others still `X`; the record and the held blocks are as before the fold. `Going.step`: one vector more.
- `Held.folded`: the state is folded and its length stored, so the loop holds the table with the new state.
- `nib32`: the constant of the reduction that the 32-byte registers read.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Field.Lanes (tab0 tab1)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The first `j` of the `N` vectors from `a` are folded.** `m0` is the machine before the fold, `m` now. -/
structure Going [Kraken.Labels] (c : TCall) (L : List (Nat × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (pv : VecHdr) (i : Nat) (a : BitVec 64) (N : Nat) (X Y : Nat → Nat → E) (m0 : MachineData) (j : Nat)
    (m : MachineData) : Prop where
  kept : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m
  touch : Touch c L P pv i m0 m
  rcd : Same m0.dmem m.dmem (recOf P i) tableBytes
  vecs : ∀ u < N, X8At m.dmem (off a (192 * u)) (if u < j then Y u else X u)

end

public section

section
variable [Host] {c : TCall} {r i : Nat} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)}

omit [Host] in
theorem Touch.mono {L' : List (Nat × Nat)} (h : Touch c L P pv i m m') (hl : ∀ r ∈ L, r ∈ L') : Touch c L' P pv i m m' :=
  ⟨h.rbp, fun o ho hx ↦ h.frame o ho fun r hr ↦ hx r (hl r hr), h.blocks, h.own⟩

/-- **The state's buffer**: its vectors are in the block, off the record and the stack. -/
theorem Held.vecs {n : Nat} {T : Table} {X : State} {v : BitVec 64 × Nat} (he : Entry c) (H : HomeC c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) (hb : (bufOf P i).state = some v) (hX : T.state = some X) :
    (stateVecs T.form.width n ≤ v.2 ∧ v.1.toNat % 64 = 0 ∧ v.1.toNat + 192 * v.2 ≤ 2 ^ 64 ∧ UsizeAt m.dmem (off (recOf P i) 160) v.1.toNat ∧ UsizeAt m.dmem (off (recOf P i) 168) (stateVecs T.form.width n) ∧ v.2 < 2 ^ 63) ∧
      (∀ u < stateVecs T.form.width n, X8At m.dmem (off v.1 (192 * u)) (X u)) ∧
      ∀ u < v.2, Seen c.S c.m0 m.dmem (off v.1 (192 * u), 192) ∧ (off v.1 (192 * u)).toNat = v.1.toNat + 192 * u ∧
        (∀ q, InRange (off v.1 (192 * u)) 192 q → TabByte P i q ∧ InRegions (P.blocks c.a.n ++ pv.block 1) q) ∧ Apart (recOf P i) tableBytes (off v.1 (192 * u)) 192 := by
  have hS := (h.table he).1.state
  rw [hb, hX] at hS
  obtain ⟨⟨⟨cap, a1, a2, a3, a4, a5, a6, a7⟩, a8⟩, b2, b3, b4⟩ := hS
  have as : ∀ a b : Nat, off (off (recOf P i) a) b = off (recOf P i) (a + b) := fun a b ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [as] at a2 a3
  have hcap : cap = v.2 := by
    have h1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt a1).2
    have h2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt a8).2
    exact h1.symm.trans h2
  subst hcap
  unfold NoWrap at b3
  refine ⟨⟨a4, b2, b3, a2, a3, a5⟩, b4, fun u hu ↦ ?_⟩
  obtain ⟨-, s2, s3, s4⟩ := h.state_seen he H hb (by omega)
  have e : (off v.1 (192 * u)).toNat = v.1.toNat + 192 * u := toNat_add_ofNat _ _ (by omega)
  refine ⟨s2.part (o := 192 * u) (k := 192) (by simp only; omega) (by decide), e, fun q hq ↦ s3 q ?_, ?_⟩
  · rw [inRange_iff (by omega), e] at hq
    exact (inRange_iff (by omega)).mpr (by omega)
  · unfold Apart at s4 ⊢
    rw [e]
    omega

/-- The buffer of an active table's state. -/
theorem Held.buffer {n : Nat} {T : Table} {X : State} (he : Entry c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) (hX : T.state = some X) : ∃ v, (bufOf P i).state = some v := by
  have := (h.table he).1.state
  rw [hX] at this
  cases hy : (bufOf P i).state with
  | none => rw [hy] at this; exact this.elim
  | some v => exact ⟨v, rfl⟩

/-- **One vector more.** -/
theorem Going.step {n N : Nat} {T : Table} {X : State} {Y : Nat → Nat → E} {v : BitVec 64 × Nat} {m0 : MachineData} {j : Nat} (he : Entry c) (H : HomeC c) (h0 : Held c r i n T σ' lines P d rk sp bytes pv m0)
    (hb : (bufOf P i).state = some v) (hX : T.state = some X) (h : Going c L σ' lines P pv i v.1 N X Y m0 j m) (hj : j < N) (hN : N ≤ v.2) (k1 : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m')
    (t : Touch c L P pv i m m') (same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (off v.1 (192 * j)) 192 q → m'.dmem.get? q = m.dmem.get? q) (hx : X8At m'.dmem (off v.1 (192 * j)) (Y j)) :
    Going c L σ' lines P pv i v.1 N X Y m0 (j + 1) m' := by
  obtain ⟨⟨-, -, hw, -⟩, -, hv⟩ := h0.vecs he H hb hX
  obtain ⟨s1, e1, -, s4⟩ := hv j (by omega)
  obtain ⟨t1, -⟩ := h0.rec_seen H
  refine ⟨k1, (h.touch.trans t).mono fun _ hr ↦ (List.mem_append.mp hr).elim id id, fun o ho ↦ (same _ (t1.stack _ (inRange_lt' ho)) fun hq ↦ ?_).trans (h.rcd o ho), fun u hu ↦ ?_⟩
  · exact not_both_of_apart s4 t1.noWrap s1.noWrap (inRange_lt' ho) hq
  · rcases Nat.lt_trichotomy u j with hl | rfl | hl
    · obtain ⟨s5, e5, -⟩ := hv u (by omega)
      rw [ite_eq_left (by omega)]
      have := h.vecs u hu
      rw [ite_eq_left hl] at this
      refine x8_keep this (Same.of_range fun q hq ↦ same q (s5.stack q hq) fun hq' ↦ ?_)
      rw [inRange_iff s5.noWrap, e5] at hq
      rw [inRange_iff s1.noWrap, e1] at hq'
      omega
    · rw [ite_eq_left (by omega)]
      exact hx
    · obtain ⟨s5, e5, -⟩ := hv u (by omega)
      rw [ite_eq_right (by omega)]
      have := h.vecs u hu
      rw [ite_eq_right (by omega)] at this
      refine x8_keep this (Same.of_range fun q hq ↦ same q (s5.stack q hq) fun hq' ↦ ?_)
      rw [inRange_iff s5.noWrap, e5] at hq
      rw [inRange_iff s1.noWrap, e1] at hq'
      omega

/-- **The state is folded.** -/
theorem Held.folded {X X' : State} {v : BitVec 64 × Nat} (he : Entry c) (H : HomeC c) (h : Held c r i (rowsAt c.a r) (weighted c r i d rk) σ' lines P d rk sp bytes pv m) (hb : (bufOf P i).state = some v)
    (hX : (tabOf c.a r i d).state = some X) (t : Touch c L P pv i m m') (k1 : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ pv.block 1) m')
    (hr : ∀ o k, o + k ≤ tableBytes → (o + k ≤ 168 ∨ 176 ≤ o) → Same m.dmem m'.dmem (off (recOf P i) o) k) (hl : UsizeAt m'.dmem (off (recOf P i) 168) (stateVecs (tabOf c.a r i d).form.width (rowsAt c.a (r + 1))))
    (hle : stateVecs (tabOf c.a r i d).form.width (rowsAt c.a (r + 1)) ≤ stateVecs (tabOf c.a r i d).form.width (rowsAt c.a r))
    (hv : ∀ u < stateVecs (tabOf c.a r i d).form.width (rowsAt c.a (r + 1)), X8At m'.dmem (off v.1 (192 * u)) (X' u)) (hc : heldClear L = true := by decide) :
    Held c r i (rowsAt c.a (r + 1)) { weighted c r i d rk with state := some X' } σ'' lines' P d rk sp bytes pv m' := by
  have hk := h.keptC H
  have hT := (h.table he).1
  have hS : StateAt m.dmem (off (recOf P i) 152) (tabOf c.a r i d).form.width (rowsAt c.a r) (bufOf P i).state (some X) := hX ▸ hT.state
  rw [hb] at hS
  obtain ⟨⟨⟨cap, a1, a2, a3, a4, a5, a6, a7⟩, a8⟩, b2, b3, -⟩ := hS
  have as : ∀ a b : Nat, off (off (recOf P i) a) b = off (recOf P i) (a + b) := fun a b ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have z0 : off (recOf P i) 0 = recOf P i := BitVec.add_zero _
  have s152 := hr 152 8 (by decide) (.inl (by decide))
  refine h.touch he H t k1 hk (h.table_of he t hk (fun o k h1 h2 ↦ hr o k h1 (by omega)) rfl rfl rfl (hT.next.keep (z0 ▸ hr 0 56 (by decide) (.inl (by decide)))) ?_ (ea_keep hT.weight (hr 200 24 (by decide) (.inr (by decide))))) hc
  rw [hb]
  refine ⟨⟨⟨cap, usize_keep a1 s152, ?_, ?_, hle.trans a4, a5, a6, a7⟩, usize_keep a8 s152⟩, b2, b3, hv⟩
  · rw [as] at a2 ⊢
    exact usize_keep a2 (hr 160 8 (by decide) (.inl (by decide)))
  · rw [as]
    exact hl

/-- **The constant of the reduction**, twice. -/
theorem nib32 {f : Nat} {own : List (BitVec 64 × Nat)} (he : Entry c) (H : HomeC c) (hk : KeptC c f σ' lines own m) :
    Seen c.S c.m0 m.dmem (addrOf ".LCPI336_6", 32) ∧ (∀ o w, (o, w) ∈ [((0 : Nat), tab0), (8, tab1), (16, tab0), (24, tab1)] → ByteWord m.dmem (addrOf ".LCPI336_6" + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 w)) ∧
      (addrOf ".LCPI336_6").toNat % 32 = 0 ∧ ∀ b ∈ own, Apart (addrOf ".LCPI336_6") 32 b.1 b.2 := by
  have ht : (".LCPI336_6", reduceNibbles ++ reduceNibbles) ∈ tableRodata := by simp [tableRodata, tableConsts]
  have hr : (addrOf ".LCPI336_6", 32) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩))))
  obtain ⟨h1, h2⟩ := he.ro_seen H hk hr (Nat.succ_pos _)
  obtain ⟨hb, ha⟩ : TableDataAt c.m0.dmem (".LCPI336_6", reduceNibbles ++ reduceNibbles) := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ ht).1
  have hb : BytesAt c.m0.dmem (addrOf ".LCPI336_6") (reduceNibbles ++ reduceNibbles) := hb
  have tb : ∀ p ∈ [((0 : Nat), tab0), (8, tab1), (16, tab0), (24, tab1)], ∀ i < 8, (reduceNibbles ++ reduceNibbles)[p.1 + i]? = some (Sym.byteOf (BitVec.ofNat 64 p.2) i) := by decide +kernel
  refine ⟨h1, fun o w hm i hi ↦ ?_, ?_, fun b hbm ↦ he.ro_own H hk hr (Nat.succ_pos _) hbm⟩
  · have h3 := tb _ hm i hi
    obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.mp h3
    have hj' : o + i < 32 := hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (h2 _ (inRange_lt' hj')).trans ((hb (o + i) hj).trans (congrArg some e))
  · have e : tableAlign ".LCPI336_6" = 32 := by decide +kernel
    rw [show tableAlign (".LCPI336_6", reduceNibbles ++ reduceNibbles).1 = 32 from e] at ha
    exact ha

omit [Host] in
/-- The check of an aligned address. -/
theorem align_ok {a : BitVec 64} {n e : Nat} (hn : n = 2 ^ e) (he : e < 64) (h : a.toNat % n = 0) : ((a + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 (n - 1)).toNat < 1 := by
  subst hn
  rw [add_ofInt_zero, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by decide) he; omega), Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end

#guard_axioms Going.step
#guard_axioms Held.folded
#guard_axioms nib32

end ProverAsm.Bus.X64.Table.Prove.Bind
