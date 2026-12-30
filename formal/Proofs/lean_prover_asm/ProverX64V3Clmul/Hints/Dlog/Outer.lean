module

public import ProverX64V3Clmul.Hints.Dlog.Steps

/-!
# `bounded_dlog`'s loops, whole

- `probe`: the probe loop `b13`-`b15` from the home slot of `y`, by `FindProof.probe_loop`; it ends
  at `b17` (through `b16`) with `(a << 17) | j` for `Index.find`'s `j`, or at `b9` with `y` missed.
- `head`: `b10`-`b12` and the probe: one lookup of `y` in the baby table's index.
- `outer`: the loop over the giant steps, by the steps left: it ends at `b17` with `bsgsLoop`'s
  result.
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters
open ProverX64V3Clmul.Hints.FindProof (Co Co.At CoRd kOf homeOf probe_loop find_of_empty find_of_found
  kOf_eq slot_some)

@[expose] public section

/-- At the probe `b13`, offset `j` from the home slot of `y`, at the giant step `a`. -/
structure Probe [Host] (k : Nat) (c : Co) (sp out G s gw : BitVec 64) (d1 : DataMem) (a j : Nat)
    (y : BitVec 64) (st : MachineState) : Prop where
  at_ : DIn k c sp out G s gw d1 b13Offset st
  rsi : reg st.data .rsi = y
  r14 : reg st.data .r14 = BitVec.ofNat 64 a
  rcx : reg st.data .rcx = BitVec.ofNat 64 ((homeOf c y + j) % c.n)

end

public section

theorem mem_rm {r : Reg64} {l : List Reg64} (h1 : r ∈ loopRegs) (h2 : l.elem r = false) :
    r ∈ loopRegs.removeAll l := by
  simp only [List.removeAll, List.mem_filter, h2, Bool.not_false, and_true]
  exact h1

variable [Host] {C : RunCfg} {k : Nat} {c : Co} {sp out G s gw : BitVec 64} {d1 : DataMem}

/-- **The probe loop** from `Probe` at the home slot of `y`: at `b17` with `(a << 17) | j` for
`Index.find`'s `j`, or at `b9` with `y` missed. -/
theorem probe (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {a : Nat} (ha : a < 2 ^ 64) (homap : Mapped d1 out 32) (hom : ∀ q, InRange out 32 q → C.Mine q) (honw : NoWrap out 32)
    (hoap : Apart out 32 c.slots (16 * c.n)) {y : BitVec 64}
    (hmiss : ∀ st', DIn k c sp out G s gw d1 b9Offset st' → reg st'.data .rsi = y →
      reg st'.data .r14 = BitVec.ofNat 64 a → c.t.find (kOf y) = none →
      Eventually C.tr R st')
    (hfound : ∀ st' e, c.t.find (kOf y) = some e →
      AtEnd k sp out s d1 (some ((a <<< 17) ||| e)) st' → Eventually C.tr R st')
    {st : MachineState} (hst : Probe k c sp out G s gw d1 a 0 y st) :
    Eventually C.tr R st := by
  refine probe_loop hco.wf (y := y) (Probe k c sp out G s gw d1 a · y)
    (fun j st P hj hfull next ↦ ?_) hst
  have hi : (homeOf c y + j) % c.n < c.n := Nat.mod_lt _ (by omega)
  have m12 : ∀ r ∈ [Reg64.rsi, .r14, .rcx], r ∈ loopRegs.removeAll [.r12] := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact mem_rm (by simp [loopRegs]) rfl
  refine step13 hp hC hco hcr hi P.at_ P.rcx (fun st1 h1 hk1 h0 ↦ ?_) fun st1 h1 hk1 h0 h12 ↦ ?_
  · exact hmiss st1 h1 ((hk1 _ (m12 .rsi (by simp))).trans P.rsi)
      ((hk1 _ (m12 .r14 (by simp))).trans P.r14) (find_of_empty hco.wf hj hfull h0)
  have hrsi1 := (hk1 _ (m12 .rsi (by simp))).trans P.rsi
  have hr141 := (hk1 _ (m12 .r14 (by simp))).trans P.r14
  have hrcx1 := (hk1 _ (m12 .rcx (by simp))).trans P.rcx
  refine step14 hp hC h1 (fun st2 h2 hk2 heq ↦ ?_) fun st2 h2 hk2 hne ↦ ?_
  · -- The key `y`: found.
    have hy : (c.t.slots[(homeOf c y + j) % c.n]!).1 = kOf y :=
      kOf_eq (h12.symm.trans (heq.trans hrsi1))
    have hfind := find_of_found hco.wf (fun h ↦ h0 (hy.trans h)) (hy ▸ slot_some hi)
    exact step16 hp hC hco hcr hi ha homap hom honw hoap h2
      ((hk2 _ (by simp [loopRegs])).trans hrcx1) ((hk2 _ (by simp [loopRegs])).trans hr141)
      fun st3 h3 ↦ hfound st3 _ hfind h3
  · -- Another key: the next slot.
    have hne' : (c.t.slots[(homeOf c y + j) % c.n]!).1 ≠ kOf y := fun h ↦
      hne (h12.trans ((congrArg (fun a : K ↦ a.lane.toBitVec) h).trans
        ((UInt64.toBitVec_ofBitVec y).trans hrsi1.symm)))
    refine step15 hp hC hco hi h2 ((hk2 _ (by simp [loopRegs])).trans hrcx1)
      fun st3 h3 hk3 h3rcx ↦ next st3 h0 hne' ⟨h3, ?_, ?_, ?_⟩
    · exact (hk3 _ (mem_rm (by simp [loopRegs]) rfl)).trans ((hk2 _ (by simp [loopRegs])).trans hrsi1)
    · exact (hk3 _ (mem_rm (by simp [loopRegs]) rfl)).trans ((hk2 _ (by simp [loopRegs])).trans hr141)
    · rw [h3rcx, Nat.mod_add_mod, Nat.add_assoc]

/-- **One lookup of `y`** at the giant step `a`, from the head `b10`: at `b17` with
`(a << 17) | j` for `Index.find`'s `j`, or at `b9` with `y` missed. -/
theorem head (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {a : Nat} (ha : a < 2 ^ 64) (homap : Mapped d1 out 32) (hom : ∀ q, InRange out 32 q → C.Mine q) (honw : NoWrap out 32)
    (hoap : Apart out 32 c.slots (16 * c.n)) {y : BitVec 64} {st : MachineState}
    (hst : DIn k c sp out G s gw d1 b10Offset st) (hr14 : reg st.data .r14 = BitVec.ofNat 64 a)
    (hy : reg st.data .rsi = y)
    (hmiss : ∀ st', DIn k c sp out G s gw d1 b9Offset st' → reg st'.data .rsi = y →
      reg st'.data .r14 = BitVec.ofNat 64 a → c.t.find (kOf y) = none →
      Eventually C.tr R st')
    (hfound : ∀ st' e, c.t.find (kOf y) = some e →
      AtEnd k sp out s d1 (some ((a <<< 17) ||| e)) st' → Eventually C.tr R st') :
    Eventually C.tr R st := by
  refine step10 hp hC hco hst hy fun st1 h1 hk1 hrcx1 hr121 ↦ ?_
  have hy1 := (hk1 _ (mem_rm (by simp [loopRegs]) rfl)).trans hy
  have ha1 := (hk1 _ (mem_rm (by simp [loopRegs]) rfl)).trans hr14
  refine step11 hp hC hco hcr h1 hrcx1 hr121
    (fun st2 h2 hk2 hf ↦ hmiss st2 h2 ((hk2 _ (mem_rm (by simp [loopRegs]) rfl)).trans hy1)
      ((hk2 _ (mem_rm (by simp [loopRegs]) rfl)).trans ha1) hf)
    fun st2 h2 hk2 ↦ ?_
  refine step12 hp hC h2 fun st3 h3 hk3 ↦ probe hp hC hco hcr ha homap hom honw hoap hmiss hfound
    ⟨h3, ?_, ?_, ?_⟩
  · exact (hk3 _ (by simp [loopRegs])).trans ((hk2 _ (mem_rm (by simp [loopRegs]) rfl)).trans hy1)
  · exact (hk3 _ (by simp [loopRegs])).trans ((hk2 _ (mem_rm (by simp [loopRegs]) rfl)).trans ha1)
  · rw [hk3 _ (by simp [loopRegs]), hk2 _ (mem_rm (by simp [loopRegs]) rfl), hrcx1, Nat.add_zero,
      Nat.mod_eq_of_lt (hco.home_lt y)]

/-- **The loop over the giant steps**, from the head with `a < G` steps done and `y` in RSI: at
`b17` with `bsgsLoop`'s result. `res` is what the loop from `x` computes, the rest of it from `y`. -/
theorem outer (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    (homap : Mapped d1 out 32) (hom : ∀ q, InRange out 32 q → C.Mine q) (honw : NoWrap out 32) (hoap : Apart out 32 c.slots (16 * c.n))
    {res : Option Nat}
    (hend : ∀ st', AtEnd k sp out s d1 res st' → Eventually C.tr R st') :
    ∀ m a y st, G.toNat - a = m → a < G.toNat → DIn k c sp out G s gw d1 b10Offset st →
      reg st.data .r14 = BitVec.ofNat 64 a → reg st.data .rsi = y →
      res = bsgsLoop c.t.find (kOf gw) m a (kOf y) → Eventually C.tr R st := by
  intro m
  induction m with
  | zero => intro a _ _ hm ha; omega
  | succ m ih =>
  intro a y st hm ha hst hr14 hy hres
  have hGlt := G.isLt
  refine head hp hC hco hcr (by omega) homap hom honw hoap hst hr14 hy (fun st1 h1 hy1 ha1 hf ↦ ?_)
    fun st1 e hf h1 ↦ hend st1 (by rw [hres, bsgsLoop, hf]; exact h1)
  have hres' : res = bsgsLoop c.t.find (kOf gw) m (a + 1) (kOf (ProverAsm.FieldE.mul64 y gw)) := by
    have hk : kOf (ProverAsm.FieldE.mul64 y gw) = kOf y * kOf gw := ProverAsm.FieldE.kOf_mul64 y gw
    rw [hres, bsgsLoop, hf, hk]
  refine step9 hp hC h1 ha1 hy1 ha (fun st2 h2 ha2 hy2 hlt ↦ ?_) fun st2 h2 hG ↦ ?_
  · exact ih (a + 1) _ st2 (by omega) hlt h2 ha2 hy2 hres'
  · refine hend st2 ?_
    rw [hres', show m = 0 by omega, bsgsLoop]
    exact h2

end

end ProverX64V3Clmul.Hints.DlogProof
