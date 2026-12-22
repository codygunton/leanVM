module

public import ProverX64V3Clmul.Hints.Find.Steps

/-!
# `GPow::find`'s loops, whole

- `probe`: the probe loop `b13`-`b15` from the home slot of `y`; it ends at `b17` (through `b16`)
  with `Index.find` of `y`, or at `b9` with `Index.find` missing `y`. Its measure is the offset of
  an empty slot from the home slot (`exists_empty`, `exists_offset`).
- `head`: `b10`-`b12` and the probe: one lookup of `y` in the coarse index.
- `outer`: the loop over the divisions by `g`, by the divisions left: it ends at `b17` with
  `resolveLoop`'s exponent, or at `b5` with `resolveLoop` missing.
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters

public section

variable [Host] {k : Nat} {c : Co} {E bound x s : BitVec 64} {d1 : DataMem}

omit [Host] in
theorem rdx_mem13 : Reg64.rdx ∈ loopRegs.removeAll [.r12] := mem_removeAll (by simp [loopRegs]) rfl
omit [Host] in
theorem r15_mem13 : Reg64.r15 ∈ loopRegs.removeAll [.r12] := mem_removeAll (by simp [loopRegs]) rfl
omit [Host] in
theorem rdi_mem13 : Reg64.rdi ∈ loopRegs.removeAll [.r12] := mem_removeAll (by simp [loopRegs]) rfl
omit [Host] in
theorem rdx_mem15 : Reg64.rdx ∈ loopRegs.removeAll [.rdi] := mem_removeAll (by simp [loopRegs]) rfl
omit [Host] in
theorem r15_mem15 : Reg64.r15 ∈ loopRegs.removeAll [.rdi] := mem_removeAll (by simp [loopRegs]) rfl

omit [Host] in
theorem slot_some {t : Index} {i : Nat} (hi : i < t.slots.size) :
    t.slots[i]? = some ((t.slots[i]!).1, (t.slots[i]!).2) := by
  rw [Array.getElem?_eq_getElem hi, getElem!_pos t.slots i hi]

/-- **The probe loop** from `Probe` at offset `j` from the home slot of `y`: at `b17` with `d`
plus `Index.find` of `y`, or at `b9` with `y` missed. -/
theorem probe (hp : Placed code k) (hdk : DfKept) (hco : c.At d1)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88) {R : MachineState → Prop}
    {d : Nat} {y : BitVec 64}
    (hmiss : ∀ st', In k c E bound x s d1 b9Offset st' → reg st'.data .rdx = BitVec.ofNat 64 d →
      reg st'.data .r15 = y → c.t.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (hfound : ∀ st' e, c.t.find (kOf y) = some e → Found k E bound s d1 (e + d) st' →
      Eventually (step1 Host.exe) R st')
    {j : Nat} {st : MachineState} (hst : Probe k c E bound x s d1 d j y st) :
    Eventually (step1 Host.exe) R st := by
  have hn := hco.n_pos
  obtain ⟨j0, hj0, hem⟩ := exists_empty hco.wf
  obtain ⟨e0, he0, hoff⟩ := exists_offset (show 0 < c.n by omega) (homeOf c y) hj0
  -- The probe meets the empty slot at offset `e0` at the latest.
  suffices h : ∀ m j st, e0 - j = m → Probe k c E bound x s d1 d j y st →
      Eventually (step1 Host.exe) R st from h _ j st rfl hst
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j st hm P
  have hje : j ≤ e0 := by
    refine Nat.le_of_not_lt fun hlt ↦ (P.full e0 hlt).1 ?_
    rw [hoff]; exact hem
  have hi : (homeOf c y + j) % c.n < c.n := Nat.mod_lt _ (by omega)
  refine step13 hp hdk hco hi P.at_ P.rdi (fun st1 h1 hk1 h0 ↦ ?_) fun st1 h1 hk1 h0 h12 ↦ ?_
  · exact hmiss st1 h1 ((hk1 _ rdx_mem13).trans P.rdx) ((hk1 _ r15_mem13).trans P.r15)
      (find_of_empty hco.wf P.j_lt P.full h0)
  refine step14 hp hdk hfr h1 (fun st2 h2 hk2 heq ↦ ?_) fun st2 h2 hk2 hne ↦ ?_
  · -- The key `y`: found.
    have hy : (c.t.slots[(homeOf c y + j) % c.n]!).1 = kOf y :=
      kOf_eq (h12.symm.trans (heq.trans ((hk1 _ r15_mem13).trans P.r15)))
    have hfind := find_of_found hco.wf (fun h ↦ h0 (hy.trans h)) (hy ▸ slot_some hi)
    refine step16 hp hdk hco hi h2 ((hk2 _ (by simp [loopRegs])).trans ((hk1 _ rdi_mem13).trans P.rdi))
      ((hk2 _ (by simp [loopRegs])).trans ((hk1 _ rdx_mem13).trans P.rdx)) fun st3 h3 ↦ ?_
    exact hfound st3 _ hfind h3
  · -- Another key: the next slot.
    have hne' : (c.t.slots[(homeOf c y + j) % c.n]!).1 ≠ kOf y := fun h ↦
      hne (h12.trans ((congrArg (fun a : K ↦ a.lane.toBitVec) h).trans
        ((UInt64.toBitVec_ofBitVec y).trans ((hk1 _ r15_mem13).trans P.r15).symm)))
    have hlt : j < e0 := Nat.lt_of_le_of_ne hje fun h ↦ h0 (by rw [h, hoff]; exact hem)
    refine step15 hp hdk hco hfr hi h2 ((hk2 _ (by simp [loopRegs])).trans ((hk1 _ rdi_mem13).trans P.rdi))
      fun st3 h3 hk3 h3rdi ↦ ?_
    have hrdx : reg st3.data .rdx = BitVec.ofNat 64 d :=
      (hk3 _ rdx_mem15).trans ((hk2 _ (by simp [loopRegs])).trans ((hk1 _ rdx_mem13).trans P.rdx))
    have hr15 : reg st3.data .r15 = y :=
      (hk3 _ r15_mem15).trans ((hk2 _ (by simp [loopRegs])).trans ((hk1 _ r15_mem13).trans P.r15))
    refine ih (e0 - (j + 1)) (by omega) (j + 1) st3 rfl ⟨h3, hrdx, hr15, ?_, by omega, ?_⟩
    · rw [h3rdi, Nat.mod_add_mod, Nat.add_assoc]
    · intro j' hj'
      rcases Nat.lt_or_ge j' j with hj | hj
      · exact P.full j' hj
      · obtain rfl : j' = j := by omega
        exact ⟨h0, hne'⟩

/-- **One lookup of `y`**, from the head `b10`: at `b17` with `d` plus `Index.find` of `y`, or at
`b9` with `y` missed. -/
theorem head (hp : Placed code k) (hdk : DfKept) (hco : c.At d1)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88) {R : MachineState → Prop}
    {d : Nat} {y : BitVec 64} {st : MachineState} (hst : In k c E bound x s d1 b10Offset st)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 d) (hy : reg st.data .r15 = y)
    (hmiss : ∀ st', In k c E bound x s d1 b9Offset st' → reg st'.data .rdx = BitVec.ofNat 64 d →
      reg st'.data .r15 = y → c.t.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (hfound : ∀ st' e, c.t.find (kOf y) = some e → Found k E bound s d1 (e + d) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine step10 hp hdk hco hfr hst hy fun st1 h1 hrdx1 hy1 hrdi1 hr12 ↦ ?_
  refine step11 hp hdk hco h1 hy1 hrdi1 hr12
    (fun st2 h2 hrdx2 hy2 hf ↦ hmiss st2 h2 (hrdx2.trans (hrdx1.trans hrdx)) hy2 hf)
    fun st2 h2 hrdx2 hy2 hrdi2 ↦ ?_
  refine step12 hp hdk hfr h2 fun st3 h3 hk3 ↦ probe hp hdk hco hfr hmiss hfound (j := 0) ⟨h3, ?_, ?_, ?_,
    by have := hco.n_pos; omega, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact (hk3 _ (by simp [loopRegs])).trans (hrdx2.trans (hrdx1.trans hrdx))
  · exact (hk3 _ (by simp [loopRegs])).trans hy2
  · rw [hk3 _ (by simp [loopRegs]), hrdi2, Nat.add_zero, Nat.mod_eq_of_lt (hco.home_lt y)]

omit [Host] in
/-- `divByG` of a lane is the machine's division. -/
theorem divByG_kOf (y : BitVec 64) : divByG (kOf y) = kOf (divB y) := kOf_eq (divByG_eq y)

/-- **The loop over the divisions by `g`**, from the head with `d < 64` divisions done and `y` in
R15: at `b17` with `resolveLoop`'s exponent, or at `b5` with `resolveLoop` missing. `res` is what
the loop from `x` computes, the rest of it from `y`. -/
theorem outer (hp : Placed code k) (hdk : DfKept) (hco : c.At d1)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88) {R : MachineState → Prop}
    {res : Option Nat}
    (hfound : ∀ st' r, res = some r → Found k E bound s d1 r st' → Eventually (step1 Host.exe) R st')
    (hmiss : ∀ st', In k c E bound x s d1 b5Offset st' → res = none →
      Eventually (step1 Host.exe) R st') :
    ∀ m d y st, 64 - d = m → d < 64 → In k c E bound x s d1 b10Offset st →
      reg st.data .rdx = BitVec.ofNat 64 d → reg st.data .r15 = y →
      res = resolveLoop c.t.find m d (kOf y) → Eventually (step1 Host.exe) R st := by
  intro m
  induction m with
  | zero => intro d _ _ hm hd; omega
  | succ m ih =>
  intro d y st hm hd hst hrdx hy hres
  refine head hp hdk hco hfr hst hrdx hy (fun st1 h1 hrdx1 hy1 hf ↦ ?_) fun st1 e hf h1 ↦ ?_
  · have hres' : res = resolveLoop c.t.find m (d + 1) (kOf (divB y)) := by
      rw [hres, resolveLoop, hf, divByG_kOf]
    refine step9 hp hdk hfr h1 hrdx1 hy1 hd (fun st2 h2 hrdx2 hy2 hd2 ↦ ?_) fun st2 h2 hd2 ↦ ?_
    · exact ih (d + 1) (divB y) st2 (by omega) hd2 h2 hrdx2 hy2 hres'
    · refine hmiss st2 h2 ?_
      rw [hres', show m = 0 by omega, resolveLoop]
  · refine hfound st1 (e + d) ?_ h1
    rw [hres, resolveLoop, hf]

end

end ProverX64V3Clmul.Hints.FindProof
