module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroTurn
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroEnd
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SwapStep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotKit
import ProverAsm.Heavy

/-!
# A sum of field elements in six vector registers (x86-64)

- `PdS`: what the two loops keep; `AccV`: eight partial sums in the registers' lanes;
- `PdS.eights`: from `7457` over the elements by eights; `PdS.ones`: the ones that are left;
- `PdS.all`: both, to `7524`: the sum of all `n` elements is in XMM0 and RCX.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF)
open ToRound
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **What the loops over the elements keep**: `f k` is at `o + 24 * k` of the object `b`, since the state `s0`. -/
structure PdS [Host] (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (K : List Region) (b : Region) (o n : Nat) (f : Nat → E) (s0 m : MachineData) : Prop where
  pt : Base c lines bl sp pf pv σ 16 m
  eff : Eff c K [(0, 16)] s0.dmem m.dmem
  els : ∀ k < n, ElemAt m.dmem (b.1 + BitVec.ofNat 64 (o + 24 * k)) (f k)
  rax : reg m .rax = b.1 + BitVec.ofNat 64 o
  kr : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg m r = reg s0 r

/-- The elements that an eights' turn names: the next eight, and the partial sums. -/
def vcE (f : Nat → E) (j e : Nat) : E := if e < 8 then f (8 * j + e) else ∑ i ∈ Finset.range j, f (8 * i + (e - 8))

/-- **The eight partial sums** after `j` turns, in the lanes of the six registers. -/
def AccV (f : Nat → E) (m : MachineData) (j : Nat) : Prop := ∀ h < 2, ∀ q < 4, ∀ t < 3, lane64 (m.zmms.get512 (vcR t h)) q = limb (toF (∑ i ∈ Finset.range j, f (8 * i + (4 * h + q)))) t

end

public section

/-- The same for the order. -/
theorem decNatLt {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : decide (BitVec.ofNat 64 n < BitVec.ofNat 64 m) = decide (n < m) :=
  decide_eq_decide.mpr (by rw [BitVec.lt_def, nat64 hn, nat64 hm])

/-- A difference of two numbers that fit. -/
theorem sub64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [← BitVec.toNat_inj, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 (by omega), nat64 ha]; exact hb), nat64 ha, nat64 (by omega), nat64 (by omega)]

theorem sumE_toF (g : Nat → E) (xs : List Nat) : sumE (fun n ↦ toF (g n)) xs = toF (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [List.map_cons, List.sum_cons, toF_add, ← ih]; rfl

theorem sum_eights (f : Nat → E) (j : Nat) : ∑ k ∈ Finset.range (8 * (j + 1)), f k = (∑ k ∈ Finset.range (8 * j), f k) + ((List.range 8).map fun e ↦ f (8 * j + e)).sum := by
  rw [show 8 * (j + 1) = 8 * j + 8 by omega, Finset.sum_range_add]
  congr 1

theorem sum_lanes (f : Nat → E) (j : Nat) : ((List.range 8).map fun q ↦ ∑ i ∈ Finset.range j, f (8 * i + q)).sum = ∑ k ∈ Finset.range (8 * j), f k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_eights, ← ih]
    simp only [Finset.sum_range_succ, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {K : List Region} {b : Region} {o n : Nat} {f : Nat → E} {s0 : MachineData} {st : MachineState} {Z : SumAt}

/-- The next state keeps the same. -/
theorem PdS.to (H : PdS c lines bl sp pf pv σ K b o n f s0 st.data) (hb : b ∈ K) (hle : o + 24 * n ≤ b.2) {m : MachineData} (p : Base c lines bl sp pf pv σ 16 m) (E : Eff c K [(0, 16)] st.data.dmem m.dmem)
    (hr : ∀ r ∈ [Reg64.rax, .rbx, .r12, .r13, .r15], reg m r = reg st.data r) : PdS c lines bl sp pf pv σ K b o n f s0 m :=
  ⟨p, H.eff.trans E, fun k hk ↦ elemSame (E.blk hb) (H.els k hk) fun t ht ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega), (hr _ (by simp)).trans H.rax,
    fun r h ↦ (hr r (List.mem_cons_of_mem _ h)).trans (H.kr r h)⟩

/-- An element's limb, as a walk loads it. -/
theorem elem_load {m : MachineData} {ro : List Nat} {ret : BitVec 64} {p : BitVec 64} {z e : Nat} {x : E} (h : ElemAt m.dmem (p + BitVec.ofNat 64 (24 * e)) x) {t : Nat} (ht : t < 3) :
    (Sym.load 1 (24 * e + 8 * t) 8).eval (LEnv m c.dc [(p, z)] ro ret) = limb (toF x) t := by
  have hb : (LEnv m c.dc [(p, z)] ro ret).base 1 = p := Env.base_eq (n := z) rfl
  obtain ⟨h0, h1, h2⟩ := h
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at h1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat] at h2
  show (LEnv m c.dc [(p, z)] ro ret).load 1 (24 * e + 8 * t) 8 = _
  interval_cases t
  · exact KeccakF.load_of_wordAt (by rw [hb]; exact h0)
  · exact KeccakF.load_of_wordAt (by rw [hb]; exact h1)
  · exact KeccakF.load_of_wordAt (by rw [hb]; exact h2)

omit [Host] in
/-- The sixteen elements of a turn add up to the sum so far. -/
theorem vcE_sum (f : Nat → E) (j : Nat) : ((List.range 16).map (vcE f j)).sum = ∑ k ∈ Finset.range (8 * (j + 1)), f k := by
  rw [sum_eights, ← sum_lanes]
  simp only [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vcE]
  norm_num
  ring

/-- The leaves of an eights' walk are its elements. -/
theorem vcL_ok {m : MachineData} {ro : List Nat} {ret : BitVec 64} {p : BitVec 64} {j : Nat} (h : ∀ e < 8, ElemAt m.dmem (p + BitVec.ofNat 64 (24 * e)) (f (8 * j + e))) (A : AccV f m j) :
    AtOk (LEnv m c.dc [(p, 192)] ro ret) (fun e ↦ toF (vcE f j e)) vcL := by
  intro q hq
  simp only [vcL, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨e, he, t, ht, rfl⟩ | ⟨h', hh, q, hq, t, ht, rfl⟩
  · rw [xorN_one, limbN_at _ _ _ ht, vcE, ite_eq_left he]
    exact elem_load (h e he) ht
  · rw [xorN_one, limbN_at _ _ _ ht, vcE, ite_eq_right (by omega), show 8 + 4 * h' + q - 8 = 4 * h' + q by omega]
    exact A h' hh q hq t ht

/-- Lanes and a register that a walk leaves with a sum of the elements `xs` named. -/
theorem isX_lane {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {at_ : List (Sym × List Nat)} {g : Nat → E} (ha : AtOk env (fun e ↦ toF (g e)) at_) {r : RegMm} {q : Nat} (hq : q < 8) {t : Nat} (ht : t < 3) {xs : List Nat}
    (h : laneIs S r q (isX at_ (limbs xs t)) = true) : lane64 (m.zmms.get512 r) q = limb (toF (xs.map g).sum) t := by
  obtain ⟨v, hv, e⟩ := laneIs_get h hq hm
  rw [e, isX_sound ha hv, xorN_limbs ht, sumE_toF]

theorem isX_reg {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {at_ : List (Sym × List Nat)} {g : Nat → E} (ha : AtOk env (fun e ↦ toF (g e)) at_) {r : Reg64} {t : Nat} (ht : t < 3) {xs : List Nat}
    (h : regIs S r (isX at_ (limbs xs t)) = true) : reg m r = limb (toF (xs.map g).sum) t := by
  obtain ⟨v, hv, e⟩ := regIs_get h hm
  rw [e, isX_sound ha hv, xorN_limbs ht, sumE_toF]

/-- **Eight elements more**: the next eight, the sum, or the ones that are left. -/
theorem PdS.eight (hZ : Z.Ok) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (hb : b ∈ K) (hle : o + 24 * n ≤ b.2) (r12 : reg s0 .r12 = BitVec.ofNat 64 (8 * (n / 8))) (rn : reg s0 Z.rn = BitVec.ofNat 64 n) (hn : n < 2 ^ 60)
    {j : Nat} (hj : j < n / 8) (H : PdS c lines bl sp pf pv σ K b o n f s0 st.data) (rcx : reg st.data .rcx = BitVec.ofNat 64 (8 * j)) (A : AccV f st.data j) (hpc : st.pc = Host.addrOf (k + Z.eights)) :
    Eventually (step1 Host.exe) (fun st' ↦ PdS c lines bl sp pf pv σ K b o n f s0 st'.data ∧ (j + 1 < n / 8 ∧ st'.pc = Host.addrOf (k + Z.eights) ∧ reg st'.data .rcx = BitVec.ofNat 64 (8 * (j + 1)) ∧ AccV f st'.data (j + 1) ∨
      st'.pc = Host.addrOf (k + Z.sum) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range n, f k) ∨
      st'.pc = Host.addrOf (k + Z.rest) ∧ reg st'.data .rdx = BitVec.ofNat 64 (8 * (n / 8)) ∧ 8 * (n / 8) < n ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range (8 * (n / 8)), f k))) st := by
  have hj8 : 8 * j + 8 ≤ n := by omega
  have hreg := (hK b hb).sub he H.pt.run H.pt.rsp H.pt.df (o := o + 24 * (8 * j)) (n := 192) (by decide) (by omega)
  refine H.pt.walkS hp he hpc 0 (w := []) (r := [(b.1 + BitVec.ofNat 64 (o + 24 * (8 * j)), 192)]) hZ.eight rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b h ↦ List.mem_singleton.mp h ▸ hreg) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  · show reg st.data .rax + (reg st.data .rcx + reg st.data .rcx * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = Env.base _ 1 + BitVec.ofInt 64 0
    rw [H.rax, rcx, Env.base_eq (b := b.1 + BitVec.ofNat 64 (o + 24 * (8 * j))) (n := 192) rfl, show (BitVec.ofNat 64 2 : BitVec 64) = 2#64 from rfl, show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl, Round.tri_toNat, Prove.add_add_ofNat]
    exact (BitVec.add_zero _).symm
  have hel : ∀ e < 8, ElemAt st.data.dmem (b.1 + BitVec.ofNat 64 (o + 24 * (8 * j)) + BitVec.ofNat 64 (24 * e)) (f (8 * j + e)) := fun e he' ↦ by
    rw [Prove.add_add_ofNat, show o + 24 * (8 * j) + 24 * e = o + 24 * (8 * j + e) by omega]
    exact H.els _ (by omega)
  have at_ := vcL_ok (c := c) (ro := roL 0 0 1) (ret := (Host.addrOf (k + 0)).toBitVec) hel A
  have e12 := (H.kr .r12 (by simp)).trans r12
  have e13 := (H.kr Z.rn hZ.rn).trans rn
  have cC : vcC.eval (sE st.data c [] [] [(b.1 + BitVec.ofNat 64 (o + 24 * (8 * j)), 192)] (Host.addrOf (k + 0)).toBitVec) = !decide (n / 8 = j + 1) := by
    show (!decide (reg st.data .r12 = BitVec.ofNat 64 8 + reg st.data .rcx)) = _
    rw [e12, rcx, ← BitVec.ofNat_add, decNat (by omega) (by omega)]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  have cE : (SBool.cmp .eq .W64 (.reg Z.rn) (.reg .r12)).eval (sE st.data c [] [] [(b.1 + BitVec.ofNat 64 (o + 24 * (8 * j)), 192)] (Host.addrOf (k + 0)).toBitVec) = decide (n = 8 * (n / 8)) := by
    show decide (reg st.data Z.rn = reg st.data .r12) = _
    rw [e12, e13, decNat (by omega) (by omega)]
  have E1 : Eff c K [(0, 16)] st.data.dmem s1.data.dmem := by
    have := walk_eff he H.pt.run L1 hK fun _ h ↦ absurd h List.not_mem_nil
    simp only [toGD, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> exact this
  have H1 : T.rsp = 16 → (∀ r ∈ [Reg64.rax, .rbx, .r12, .r13, .r15], (r, Sym.reg r) ∈ T.regs) → PdS c lines bl sp pf pv σ K b o n f s0 s1.data := fun h1 h2 ↦ H.to hb hle (h1 ▸ p1) E1 fun r hr ↦ W.keptS (h2 r hr)
  obtain ⟨S1, hm, hl⟩ := W.raw
  have fin : vcEnd S1 = true → n / 8 = j + 1 → InXmm s1.data .mm0 (reg s1.data .rcx) (∑ k ∈ Finset.range (8 * (n / 8)), f k) := fun h h' ↦ by
    simp only [vcEnd, Bool.and_eq_true] at h
    rw [h', ← vcE_sum]
    exact ⟨isX_lane hm at_ (by decide) (by decide) h.1.1, isX_lane hm at_ (by decide) (by decide) h.1.2, isX_reg hm at_ (by decide) h.2⟩
  simp only [toGD, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · have h1 := cC.symm.trans (W.conds (vcC, true) (by simp))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    refine .done _ ⟨H1 rfl (by simp [keepRs]), .inl ⟨by omega, W.stop, ?_, fun h hh q hq t ht ↦ ?_⟩⟩
    · refine (W.regs (.rcx, .bin .add .W64 (.lit 8) (.reg .rcx)) (by simp)).trans ?_
      show BitVec.ofNat 64 8 + reg st.data .rcx = _
      rw [rcx, ← BitVec.ofNat_add, show 8 + 8 * j = 8 * (j + 1) by omega]
    · have hl : vcOk S1 = true := hl
      simp only [vcOk, List.all_eq_true, List.mem_range] at hl
      have := isX_lane hm at_ (r := vcR t h) (q := q) (by omega) ht (xs := [4 * h + q, 8 + 4 * h + q]) (hl h hh q hq t ht)
      rw [this, Finset.sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vcE, ite_eq_left (show 4 * h + q < 8 by omega), ite_eq_right (show ¬8 + 4 * h + q < 8 by omega), show 8 + 4 * h + q - 8 = 4 * h + q by omega, add_zero]
      rw [add_comm]
  · have h1 := cC.symm.trans (W.conds (vcC, false) (by simp))
    have h2 := cE.symm.trans (W.conds (.cmp .eq .W64 (.reg Z.rn) (.reg .r12), true) (by simp))
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1 h2
    refine .done _ ⟨H1 rfl (by simp [keepRs]), .inr (.inl ⟨W.stop, ?_⟩)⟩
    have := fin hl h1
    rwa [← h2] at this
  · have h1 := cC.symm.trans (W.conds (vcC, false) (by simp))
    have h2 := cE.symm.trans (W.conds (.cmp .eq .W64 (.reg Z.rn) (.reg .r12), false) (by simp))
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    exact .done _ ⟨H1 rfl (by simp [keepRs]), .inr (.inr ⟨W.stop, (W.regs (.rdx, .reg .r12) (by simp)).trans e12, by omega, fin hl h1⟩)⟩

/-- **All the eights.** -/
theorem PdS.eights (hZ : Z.Ok) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (hb : b ∈ K) (hle : o + 24 * n ≤ b.2) (r12 : reg s0 .r12 = BitVec.ofNat 64 (8 * (n / 8))) (rn : reg s0 Z.rn = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    ∀ (N j : Nat) (st : MachineState), n / 8 - j = N → j < n / 8 → PdS c lines bl sp pf pv σ K b o n f s0 st.data → reg st.data .rcx = BitVec.ofNat 64 (8 * j) → AccV f st.data j → st.pc = Host.addrOf (k + Z.eights) →
      Eventually (step1 Host.exe) (fun st' ↦ PdS c lines bl sp pf pv σ K b o n f s0 st'.data ∧ (st'.pc = Host.addrOf (k + Z.sum) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range n, f k) ∨
        st'.pc = Host.addrOf (k + Z.rest) ∧ reg st'.data .rdx = BitVec.ofNat 64 (8 * (n / 8)) ∧ 8 * (n / 8) < n ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range (8 * (n / 8)), f k))) st := by
  intro N
  induction N with
  | zero => intro j st hN hj; omega
  | succ N ih =>
    intro j st hN hj H rcx A hpc
    refine (H.eight hZ hp he hK hb hle r12 rn hn hj rcx A hpc).bind fun s1 ⟨H1, h1⟩ ↦ ?_
    rcases h1 with ⟨h1, h2, h3, h4⟩ | h1
    · exact ih (j + 1) s1 (by omega) h1 H1 h3 h4 h2
    · exact .done _ ⟨H1, h1⟩

/-- **One element more**. -/
theorem PdS.ones (hZ : Z.Ok) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (hb : b ∈ K) (hle : o + 24 * n ≤ b.2) (hn : n < 2 ^ 60) :
    ∀ (N j : Nat) (st : MachineState), n - j = N → j < n → PdS c lines bl sp pf pv σ K b o n f s0 st.data → reg st.data .rdx = BitVec.ofNat 64 j → reg st.data .rsi = BitVec.ofNat 64 (n - j) →
      InXmm st.data .mm0 (reg st.data .rcx) (∑ k ∈ Finset.range j, f k) → st.pc = Host.addrOf (k + Z.one) →
      Eventually (step1 Host.exe) (fun st' ↦ PdS c lines bl sp pf pv σ K b o n f s0 st'.data ∧ st'.pc = Host.addrOf (k + Z.sum) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range n, f k)) st := by
  intro N
  induction N with
  | zero => intro j st hN hj; omega
  | succ N ih =>
    intro j st hN hj H rdx rsi A hpc
    have hreg := (hK b hb).sub he H.pt.run H.pt.rsp H.pt.df (o := o + 24 * j) (n := 24) (by decide) (by omega)
    refine H.pt.walkS hp he hpc 0 (w := []) (r := [(b.1 + BitVec.ofNat 64 (o + 24 * j), 24)]) hZ.one rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b h ↦ List.mem_singleton.mp h ▸ hreg) .nil
      (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
    · show reg st.data .rax + (reg st.data .rdx + reg st.data .rdx * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = Env.base _ 1 + BitVec.ofInt 64 0
      rw [H.rax, rdx, Env.base_eq (b := b.1 + BitVec.ofNat 64 (o + 24 * j)) (n := 24) rfl, show (BitVec.ofNat 64 2 : BitVec 64) = 2#64 from rfl, show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl, Round.tri_toNat, Prove.add_add_ofNat]
      exact (BitVec.add_zero _).symm
    have hel : ElemAt st.data.dmem (b.1 + BitVec.ofNat 64 (o + 24 * j) + BitVec.ofNat 64 (24 * 0)) (f j) := by
      rw [Prove.add_add_ofNat]; exact H.els _ hj
    have ld : ∀ {t : Nat}, t < 3 → (Sym.load 1 (24 * 0 + 8 * t) 8).eval (sE st.data c [] [] [(b.1 + BitVec.ofNat 64 (o + 24 * j), 24)] (Host.addrOf (k + 0)).toBitVec) = limb (toF (f j)) t := fun ht ↦ elem_load (ro := roL 0 0 1) hel ht
    have main : ∀ g, T = toGF Z g → Eventually (step1 Host.exe) (fun st' ↦ PdS c lines bl sp pf pv σ K b o n f s0 st'.data ∧ st'.pc = Host.addrOf (k + Z.sum) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range n, f k)) s1 := by
      rintro g rfl
      have H1 : PdS c lines bl sp pf pv σ K b o n f s0 s1.data := H.to hb hle p1 (walk_eff he H.pt.run L1 hK fun _ h ↦ absurd h List.not_mem_nil) fun r hr ↦ W.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      have cC : (!decide (n - j = 1)) = g := by
        have := W.conds (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rsi) (.lit 1)) (.lit 0)), g) (by simp [toGF])
        have : (!decide (reg st.data .rsi - BitVec.ofNat 64 1 = BitVec.ofNat 64 0)) = g := this
        rw [rsi, sub64 (by omega) (by omega), decNat (by omega) (by omega)] at this
        rw [← this]
        congr 1
        exact decide_eq_decide.mpr (by omega)
      obtain ⟨S1, hm, hl⟩ := W.raw
      simp only [toGF, Bool.and_eq_true] at hl
      obtain ⟨a0, a1, a2⟩ := A
      have hs : toF (∑ k ∈ Finset.range (j + 1), f k) = (toF (∑ k ∈ Finset.range j, f k)).add (toF (f j)) := by rw [Finset.sum_range_succ, toF_add]
      have A1 : InXmm s1.data .mm0 (reg s1.data .rcx) (∑ k ∈ Finset.range (j + 1), f k) := by
        unfold InXmm
        rw [hs]
        refine ⟨lane_eq hm (by decide) hl.1 ?_, lane_eq hm (by decide) hl.2 ?_, (W.regs (.rcx, .bin .xor .W64 (.reg .rcx) (.load 1 16 8)) (by simp [toGF])).trans ?_⟩
        · show lane64 (st.data.zmms.get512 .mm0) 0 ^^^ (Sym.load 1 (24 * 0 + 8 * 0) 8).eval _ = _
          rw [a0, ld (by decide)]; rfl
        · show lane64 (st.data.zmms.get512 .mm0) 1 ^^^ (Sym.load 1 (24 * 0 + 8 * 1) 8).eval _ = _
          rw [a1, ld (by decide)]; rfl
        · show reg st.data .rcx ^^^ (Sym.load 1 (24 * 0 + 8 * 2) 8).eval _ = _
          rw [a2, ld (by decide)]; rfl
      cases g with
      | false =>
        simp only [Bool.not_eq_false', decide_eq_true_eq] at cC
        rw [show j + 1 = n by omega] at A1
        exact .done _ ⟨H1, W.stop, A1⟩
      | true =>
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at cC
        refine ih (j + 1) s1 (by omega) (by omega) H1 ?_ ?_ A1 W.stop
        · refine (W.regs (.rdx, .bin .add .W64 (.reg .rdx) (.lit 1)) (by simp [toGF])).trans ?_
          show reg st.data .rdx + BitVec.ofNat 64 1 = _
          rw [rdx, ← BitVec.ofNat_add]
        · refine (W.regs (.rsi, .bin .sub .W64 (.reg .rsi) (.lit 1)) (by simp [toGF])).trans ?_
          show reg st.data .rsi - BitVec.ofNat 64 1 = _
          rw [rsi, sub64 (by omega) (by omega), Nat.sub_sub]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    exact hT.elim (main true) (main false)

/-- **The ones that are left**. -/
theorem PdS.rest (hZ : Z.Ok) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (hb : b ∈ K) (hle : o + 24 * n ≤ b.2) (hn : n < 2 ^ 60) (rn : reg s0 Z.rn = BitVec.ofNat 64 n) {j : Nat} (hj : j < n)
    (H : PdS c lines bl sp pf pv σ K b o n f s0 st.data) (rdx : reg st.data .rdx = BitVec.ofNat 64 j) (A : InXmm st.data .mm0 (reg st.data .rcx) (∑ k ∈ Finset.range j, f k)) (hpc : st.pc = Host.addrOf (k + Z.rest)) :
    Eventually (step1 Host.exe) (fun st' ↦ PdS c lines bl sp pf pv σ K b o n f s0 st'.data ∧ st'.pc = Host.addrOf (k + Z.sum) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range n, f k)) st := by
  refine H.pt.walkS hp he hpc 0 (w := []) (r := []) hZ.ones rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have H1 : PdS c lines bl sp pf pv σ K b o n f s0 s1.data := H.to hb hle p1 (walk_eff he H.pt.run L1 hK fun _ h ↦ absurd h List.not_mem_nil) fun r hr ↦ W.keptS (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [toGE, keepRs])
  obtain ⟨S1, hm, hl⟩ := W.raw
  simp only [toGE, Bool.and_eq_true] at hl
  obtain ⟨a0, a1, a2⟩ := A
  refine H1.ones hZ hp he hK hb hle hn (n - j) j s1 rfl hj ((W.keptS (by simp [toGE, keepRs])).trans rdx) ?_ ⟨lane_eq hm (by decide) hl.1 a0, lane_eq hm (by decide) hl.2 a1, (W.keptS (by simp [toGE, keepRs])).trans a2⟩ W.stop
  refine (W.regs (.rsi, .bin .sub .W64 (.reg Z.rn) (.reg .rdx)) (by simp [toGE])).trans ?_
  show reg st.data Z.rn - reg st.data .rdx = _
  rw [(H.kr Z.rn hZ.rn).trans rn, rdx, sub64 (by omega) (by omega)]

/-- **All the elements**, from registers that are zero: by eights first (`g`), or one by one. -/
theorem PdS.all (hZ : Z.Ok) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (hb : b ∈ K) (hle : o + 24 * n ≤ b.2) (r12 : reg s0 .r12 = BitVec.ofNat 64 (8 * (n / 8))) (rn : reg s0 Z.rn = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 60) (h0 : 0 < n) {g : Bool} (hg : g = true → 8 ≤ n) (H : PdS c lines bl sp pf pv σ K b o n f s0 st.data) (rcx : reg st.data .rcx = 0#64) (rdx : g = false → reg st.data .rdx = 0#64)
    (zl : ∀ r ∈ (if g then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]), ∀ q < (if g then 4 else 2), lane64 (st.data.zmms.get512 r) q = 0#64) (hpc : st.pc = Host.addrOf (k + if g then Z.eights else Z.rest)) :
    Eventually (step1 Host.exe) (fun st' ↦ PdS c lines bl sp pf pv σ K b o n f s0 st'.data ∧ st'.pc = Host.addrOf (k + Z.sum) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ k ∈ Finset.range n, f k)) st := by
  cases g with
  | true =>
    have hg := hg rfl
    refine (H.eights hZ hp he hK hb hle r12 rn hn _ 0 st rfl (by omega) rcx (fun h hh q hq t ht ↦ ?_) hpc).bind fun s2 ⟨H2, h2⟩ ↦ ?_
    · rw [Finset.sum_range_zero, zl _ (by interval_cases h <;> interval_cases t <;> simp [vcR]) q hq]
      interval_cases t <;> rfl
    · rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3, h4, h5⟩
      · exact .done _ ⟨H2, h2, h3⟩
      · exact H2.rest hZ hp he hK hb hle hn rn h4 h3 h5 h2
  | false => exact H.rest hZ hp he hK hb hle hn rn h0 (rdx rfl) ⟨zl _ (by simp) 0 (by simp), zl _ (by simp) 1 (by simp), rcx⟩ hpc

end

end

#guard_axioms PdS.eights
#guard_axioms PdS.rest
#guard_axioms PdS.all

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
