module

public import ProverAsm.Whir.Rec.Sparse.Steps
public import ProverAsm.Whir.Rec.Sparse.Walks1
public import ProverAsm.Contract.Sort.Specs
import all ProverAsm.Whir.Rec.Sparse.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Bus.X64.Sort.Kit
import ProverAsm.Heavy

/-!
# The sparse arm: the occupied windows are marked (x86-64)

`marks_set`: from 4870 to 4910. The code takes a zeroed byte for each window of `2 ^ 10` positions and sets that of each nonzero's window. `marked ys w`: a nonzero of `ys` is in window `w`.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Contract.Sort
open ProverAsm.Commit.X64.Keep (sub_nat ult_nat eq_nat add_nat mul_nat)
open ProverAsm.Whir.Rec.OpenFirst (part_ok parts_apart extra_of)
open ProverX64V3Clmul.Whir.Open.HeapWalk (shift_add)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- A nonzero of `ys` is in window `w`. -/
def marked (ys : List (Nat × E)) (w : Nat) : Bool := ys.any fun pv ↦ pv.1 / 1024 == w

/-- The marks of `N` windows from `o`. -/
def MarksAt (d : DataMem) (o : BitVec 64) (N : Nat) (ys : List (Nat × E)) : Prop := ∀ w < N, d.get? (o + BitVec.ofNat 64 w) = some (if marked ys w then 1 else 0)

/-- What the code writes before the call, and the `Vec` of the marks. -/
def limH : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 208, 216), (0, 1920, 1928)]
def limI : List (Nat × Nat × Nat) := [(0, 384, 408)]

end

public section

theorem site_marks : (4887, some rustAllocZeroedLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem low_six : ∀ n < 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 n := by decide +kernel

theorem shr_win {x : Nat} (hx : x < 2 ^ 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (x / 1024) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 10) = 10 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 x >>> 10).toNat = _
  rw [BitVec.toNat_ushiftRight, nat64 hx, nat64 (by omega), Nat.shiftRight_eq_div_pow]

theorem add_same (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by simp only [BinOp.apply, low_W64, ext_W64]

/-- A byte of a region that a leaf wrote. -/
theorem leaf_byte [Kraken.Labels] {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} {ret : BitVec 64} {Sy : SState} (hm : Match (A.env g d ret) Sy d') {r o : Nat} {v : Sym} (h : findWrite r o (Sy.mem ++ Sy.known) = some (v, 0)) {b : BitVec 64} {n : Nat}
    (hb : (A.regions g)[r]? = some (b, n)) (ho : o < n) : d'.dmem.get? (b + BitVec.ofNat 64 o) = some (Sym.byteOf (v.eval (A.env g d ret)) 0) := by
  rw [hm.withKnownMemory.mem r b n hb o ho]
  show (match findWrite r o (Sy.mem ++ Sy.known) with | some (v, t) => some (Sym.byteOf (v.eval (A.env g d ret)) t) | none => _) = _
  rw [h]

theorem marked_take {ys : List (Nat × E)} {t : Nat} (ht : t < ys.length) (w : Nat) : marked (ys.take (t + 1)) w = (marked (ys.take t) w || ys[t].1 / 1024 == w) := by
  unfold marked
  rw [List.take_succ_eq_append_getElem ht, List.any_append]
  simp

theorem elems_keep {d d' : DataMem} {p : BitVec 64} {c : Nat} {own : List (BitVec 64 × Nat)} {ys : List (Nat × E)} (h : ElemsAt UsizeEAt 32 d p ys) (hs : OwnSame own d d') (hp : (p, c) ∈ own) (hc : 32 * ys.length ≤ c) : ElemsAt UsizeEAt 32 d' p ys :=
  ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.usizeEAt_local h fun i hi ↦ Eqs.ofOwn hs (.inr ⟨_, hp, rfl, hc⟩) i hi

theorem marks_keep {d d' : DataMem} {o : BitVec 64} {N : Nat} {own : List (BitVec 64 × Nat)} {ys : List (Nat × E)} (h : MarksAt d o N ys) (hs : OwnSame own d d') (ho : (o, N) ∈ own) : MarksAt d' o N ys := fun w hw ↦
  (Eqs.ofOwn hs (.inr ⟨_, ho, rfl, Nat.le_refl _⟩) w hw).trans (h w hw)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}
  {p o : BitVec 64} {n N : Nat} {ys : List (Nat × E)}

/-- **The marks' loop** (4899), `t` nonzeros before. -/
theorem marks_loop {q12 : BitVec 64} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) {mA : MachineData} (h1 : ∀ b ∈ own1, b ∈ own) (hp : (p, 32 * n) ∈ own) (hno : (o, N) ∉ own) (hl : ys.length = n) (hn : n < 2 ^ 20) (hN : N < 2 ^ 20)
    (hys : ElemsAt UsizeEAt 32 mA.dmem p ys) (hlt : ∀ pv ∈ ys, pv.1 < N * 1024) (ws : Ws m0 [(944, 10), (384, o.toNat), (392, N)] mA)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines ((o, N) :: own) L st'.data → StepKept m0 own mA st'.data → MarksAt st'.data.dmem o N ys → reg st'.data .r13 = 1 → reg st'.data .r12 = q12 → st'.pc = Host.addrOf (k + 4910) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) {t : Nat} {st : MachineState}, t + r = n → 0 < r → Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines ((o, N) :: own) L st.data → StepKept m0 own mA st.data → MarksAt st.data.dmem o N (ys.take t) →
      reg st.data .rcx = p → reg st.data .rdx = BitVec.ofNat 64 (32 * t) → reg st.data .rax = BitVec.ofNat 64 (32 * n) → reg st.data .r13 = 1 → reg st.data .r12 = q12 → st.pc = Host.addrOf (k + 4899) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero => intro _ _ _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ r ih => ?_
  intro t st ht _ hM hs hK rcx rdx rax r13 r12 hpc hr
  have ht' : t < ys.length := by omega
  have hp' : (p, 32 * n) ∈ (o, N) :: own := List.mem_cons_of_mem _ hp
  have ho' : (o, N) ∈ (o, N) :: own := List.mem_cons_self
  have hne : (p, 32 * n) ≠ (o, N) := fun e ↦ hno (e ▸ hp)
  have hx : ys[t].1 < N * 1024 := hlt _ (List.getElem_mem ht')
  have hw : ys[t].1 / 1024 < N := by omega
  have ws' := ws.keep hs.1 rfl
  have hys' : ElemsAt UsizeEAt 32 st.data.dmem p ys := ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.usizeEAt_local hys fun i hi ↦ Eqs.ofOwn hs.2 (.inr ⟨_, hp, rfl, by show 32 * ys.length ≤ 32 * n; rw [hl]⟩) i hi
  have hx0 : WordAt st.data.dmem (p + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 ys[t].1).toNat := by
    rw [nat64 (by omega), BitVec.add_zero]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (hys' t ht').1
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [p + BitVec.ofNat 64 (32 * t), o + BitVec.ofNat 64 (ys[t].1 / 1024), p, BitVec.ofNat 64 (32 * t), BitVec.ofNat 64 (32 * n), BitVec.ofNat 64 N, o, BitVec.ofNat 64 ys[t].1]
  have ho : ys[t].1 / 1024 + 1 ≤ (o, N).2 := hw
  have hq : 32 * t + 8 ≤ (p, 32 * n).2 := by show 32 * t + 8 ≤ 32 * n; omega
  have hE : Extra S m0 st.data [(p + BitVec.ofNat 64 (32 * t), 8), (o + BitVec.ofNat 64 (ys[t].1 / 1024), 1)] := extra_of C.home hM.kept (fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Nat.succ_pos 7, _, hp', _, rfl, hq⟩
    · exact ⟨Nat.succ_pos 0, _, ho', _, rfl, ho⟩) (List.pairwise_cons.mpr ⟨fun r hr ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact parts_apart hM.kept hp' ho' hne hq ho (Nat.succ_pos 7) (Nat.succ_pos 0), List.pairwise_singleton _ _⟩)
  have esh : BinOp.apply .shr .W64 (BitVec.ofNat 64 ys[t].1) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (ys[t].1 / 1024) := shr_win (by omega)
  have inb : ∀ {b : Bool}, (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 ys[t].1) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 N)) = b → b = false := fun h ↦ by
    rw [esh, ult_nat (by omega) (by omega), decide_eq_true hw] at h
    exact h.symm
  have ed : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 (32 * t)) = BitVec.ofNat 64 (32 * (t + 1)) := by rw [add_nat]; congr 1; omega
  have more : ∀ {b : Bool}, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (32 * n)) (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 (32 * t)))) = b → (b = true ↔ 0 < r) := fun h ↦ by
    rw [ed, eq_nat (by omega) (by omega)] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have step : ∀ {lf : Leaf} {s1 : MachineState}, lf.Holds (aJ.envAt k g st.data) k s1 → lf.S.reg .rsp = some (.ptr 0 8) → writesWithin lf.S [(2, 0, 1)] = true → findWrite 2 0 (lf.S.mem ++ lf.S.known) = some (.lit 1, 0) →
      Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines ((o, N) :: own) L s1.data ∧ StepKept m0 own mA s1.data ∧ MarksAt s1.data.dmem o N (ys.take (t + 1)) ∧ ∀ r {v : Sym}, lf.S.reg r = some v → reg s1.data r = v.eval (aJ.envAt k g st.data) := by
    intro lf s1 hh a1 a2 a3
    obtain ⟨hM1, f1, o1, -, rg, -, hw1⟩ := C.endW (own2 := own) hM hh hE rfl h1 (fun _ hb ↦ List.mem_cons_of_mem _ hb) recFrame 8 a1 (by omega) [(2, 0, 1)] a2 fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      exact .inr ⟨1, _, rfl, rfl, Nat.le_refl _, _, ho', hno, fun q hq ↦ (part_ok hM.kept ho' ho (by decide)).2.2.2.2 q hq⟩
    rw [show frOf [(2, 0, 1)] = [] from rfl, List.append_nil] at hM1
    refine ⟨hM1, hs.trans ⟨f1, o1⟩, fun w hwN ↦ ?_, rg⟩
    rw [marked_take ht']
    by_cases he : ys[t].1 / 1024 = w
    · subst he
      have := leaf_byte hh.1 a3 (b := o + BitVec.ofNat 64 (ys[t].1 / 1024)) (n := 1) rfl (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      simp only [beq_self_eq_true, Bool.or_true, ite_true]
      show some (Sym.byteOf (BitVec.ofNat 64 1) 0) = some 1
      decide
    · rw [beq_eq_false_iff_ne.mpr he, Bool.or_false, ← hK w hwN]
      have hb := part_ok hM.kept ho' (o := w) (n := 1) (by show w + 1 ≤ N; omega) (by decide)
      refine hw1 _ (hM.kept.own_stk C.home ho' (hb.2.2.2.2 _ (ProverAsm.Runtime.inRange_self (by decide)))) fun y hy j r' e1 e2 ↦ ?_
      obtain rfl := List.mem_singleton.mp hy
      obtain rfl : j = 1 := by simpa using e1
      cases e2
      have e : (o + BitVec.ofNat 64 (ys[t].1 / 1024)).toNat = o.toNat + ys[t].1 / 1024 := (part_ok hM.kept ho' ho (by decide)).2.2.1
      show ¬ ((o + BitVec.ofNat 64 (ys[t].1 / 1024)).toNat + 0 ≤ (o + BitVec.ofNat 64 w).toNat ∧ (o + BitVec.ofNat 64 w).toNat < (o + BitVec.ofNat 64 (ys[t].1 / 1024)).toNat + 1)
      rw [show (o + BitVec.ofNat 64 w).toNat = o.toNat + w from hb.2.2.1, e]
      omega
  refine C.go hM hpc hr vJ (A := aJ) (g := g) (es := [(p + BitVec.ofNat 64 (32 * t), 8), (o + BitVec.ofNat 64 (ys[t].1 / 1024), 1)]) rfl hE ⟨.inl rfl, .inr (.inr rcx), .inr (.inr rdx), .inr (.inr rax), trivial⟩
    ⟨⟨rfl, .inl ⟨rfl, by decide, ws'.get (o := 944) (v := 10) (by simp)⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws'.get (o := 384) (v := o.toNat) (by simp)⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, hx0⟩⟩, trivial⟩
    ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s1 hh _ ↦ absurd (inb hh.2.1.1) (by decide), fun s1 hh hr1 ↦ ?_, fun s1 hh hr1 ↦ ?_, trivial⟩ (aliases := ⟨⟨0, _, rfl, rfl, ?_⟩, ⟨1, _, rfl, rfl, ?_⟩, trivial⟩)
  · have := ws'.get (o := 392) (v := N) (by simp)
    show FrWord m0 392 (BitVec.ofNat 64 N).toNat st.data
    rwa [nat64 (by omega)]
  · obtain ⟨a1, a2, a3, rg⟩ := step hh rfl (by decide +kernel) (by decide +kernel)
    exact ih (t := t + 1) (by omega) ((more hh.2.1.1).mp rfl) a1 a2 a3 (rg .rcx rfl) ((rg .rdx rfl).trans ed) (rg .rax rfl) ((rg .r13 rfl).trans r13) ((rg .r12 rfl).trans r12) hh.2.2 hr1
  · obtain ⟨a1, a2, a3, rg⟩ := step hh rfl (by decide +kernel) (by decide +kernel)
    have hm := mt (more hh.2.1.1).mpr (by decide)
    rw [show t + 1 = ys.length by omega, List.take_length] at a3
    exact cont s1 a1 a2 a3 ((rg .r13 rfl).trans r13) ((rg .r12 rfl).trans r12) hh.2.2 hr1
  · exact (add_same _ _).trans (BitVec.add_zero _).symm
  · refine (show _ = BinOp.apply .add .W64 o (BinOp.apply .shr .W64 (BitVec.ofNat 64 ys[t].1) (BitVec.ofNat 64 10)) from rfl).trans ?_
    rw [esh, add_same]
    exact (BitVec.add_zero _).symm

/-- **The windows are marked**: from 4870 to 4910. `D`: the domain's logarithm. -/
theorem marks_set {D : Nat} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hz : RustAllocZeroedSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data)
    (h1 : ∀ b ∈ own1, b ∈ own) (hp : (p, 32 * n) ∈ own) (hl : ys.length = n) (hn0 : 0 < n) (hn : n < 2 ^ 20) (hD : 10 ≤ D ∧ D ≤ 27) (hys : ElemsAt UsizeEAt 32 st.data.dmem p ys) (hlt : ∀ pv ∈ ys, pv.1 < 2 ^ D)
    (ws : Ws m0 [(936, D), (944, 10), (616, p.toNat), (624, n)] st.data) (r13 : reg st.data .r13 = 1) (hpc : st.pc = Host.addrOf (k + 4870)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' o, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((o, 2 ^ (D - 10)) :: own) (L ++ frOf limH ++ frOf limI) st'.data → FrSame m0 recFrame frN (frOf limH ++ frOf limI) st.data.dmem st'.data.dmem →
      OwnSame own st.data.dmem st'.data.dmem → (o, 2 ^ (D - 10)) ∉ own → Ws m0 [(200, D - 10), (1912, 10), (376, 2 ^ (D - 10)), (384, o.toNat), (392, 2 ^ (D - 10))] st'.data → MarksAt st'.data.dmem o (2 ^ (D - 10)) ys →
      reg st'.data .r13 = 1 → reg st'.data .r12 = BitVec.ofNat 64 D → st'.pc = Host.addrOf (k + 4910) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hpow : 2 ^ (D - 10) < 2 ^ 20 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (D - 10) := Nat.two_pow_pos _
  have hD2 : 2 ^ D = 2 ^ (D - 10) * 1024 := by rw [show 1024 = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  have esub : BinOp.apply .sub .W64 (BitVec.ofNat 64 D) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (D - 10) := sub_nat (by omega) (by omega)
  have elow : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .sub .W64 (BitVec.ofNat 64 D) (BitVec.ofNat 64 10))) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (D - 10) := by rw [esub]; exact low_six _ (by omega)
  have eN : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .sub .W64 (BitVec.ofNat 64 D) (BitVec.ofNat 64 10))) (BitVec.ofNat 64 63)) = BitVec.ofNat 64 (2 ^ (D - 10)) := by
    rw [elow, shl_nat 1 (by omega), Nat.one_mul]
  have wv : ∀ {m : MachineData} {o v : Nat}, v < 2 ^ 64 → FrWord m0 o v m → FrWord m0 o (BitVec.ofNat 64 v).toNat m := fun hv h ↦ by rwa [nat64 hv]
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 D]
  refine C.go hM hpc hr vH (A := aH) (g := g) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr r13), trivial⟩ ⟨⟨rfl, .inl ⟨rfl, by decide, wv (by omega) (ws.get (o := 936) (v := D) (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws.get (o := 944) (v := 10) (by simp)⟩⟩, trivial⟩
    ⟨trivial, rfl, trivial⟩ ⟨fun s1 h1 _ ↦ ?_, fun s1 hh1 hr1 ↦ ?_, trivial⟩
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .sub .W64 (BitVec.ofNat 64 D) (BitVec.ofNat 64 10))) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 63) = true := h1.2.1.1
    rw [elow, eq_nat (by omega) (by decide), decide_eq_false (by omega)] at h
    exact absurd h (by decide)
  obtain ⟨hM1, f1, o1, fw1, rg1, -⟩ := C.end0 hM hh1 noExtra rfl (recFrame + 8) 0 rfl (by omega) limH (by decide +kernel) (by decide)
  have W1 : Ws m0 [(200, D - 10), (1912, 10)] s1.data := by
    have a1 := fw1 (o := 200) (v := .bin .sub .W64 (.var 18) (.lit 10)) (by decide +kernel)
    have a2 := fw1 (o := 1912) (v := .lit 10) (by decide +kernel)
    have e : (Sym.eval (aH.envAt k g st.data) (.bin .sub .W64 (.var 18) (.lit 10))).toNat = D - 10 := (congrArg BitVec.toNat esub).trans (nat64 (by omega))
    rw [e] at a1
    exact .cons a1 (.cons a2 .nil)
  refine C.zeroed hz hSr site_marks hM1 hh1.2.2.1 hh1.2.2.2 hr1 (n := 2 ^ (D - 10)) hpos ((congrArg BitVec.toNat ((rg1 .rdi rfl).trans eN)).trans (nat64 (by omega))) (rg1 .rsi rfl)
    (fun s2 σ2 hM2 hpc2 h0 sk2' hsv2 hr2 hstop ↦ ?_) fun s2 σ2 hM2 sk2 hpc2 h0 hzs hno hsv2 hr2 ↦ ?_
  · have W2 := (ws.keep f1 rfl).keep sk2'.1 rfl
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 (2 ^ (D - 10)), BitVec.ofNat 64 n, p]
    refine C.go hM2 hpc2 (.refl s2) vI (A := aI) (g := g2) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), .inr (.inr (((hsv2 .rbx rfl).trans (rg1 .rbx rfl)).trans eN)), trivial⟩
      ⟨⟨rfl, .inl ⟨rfl, by decide, wv (by omega) (W2.get (o := 624) (v := n) (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, W2.get (o := 616) (v := p.toNat) (by simp)⟩⟩, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun s3 h3 hr3 ↦ ?_, fun s3 h3 _ ↦ absurd ((is_eq h3.2.1.2.1).mp ((and_same _).trans h0)) (by decide), fun s3 h3 _ ↦ absurd ((is_eq h3.2.1.2.1).mp ((and_same _).trans h0)) (by decide), trivial⟩
    obtain ⟨hM3, -, -, -, rg3, -⟩ := C.end0 hM2 h3 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
    exact C.refused hM3 h3.2.2 hr3 (A := aR 7926 7931 1) (al := 1) (by decide) vRO (g := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) rfl ⟨.inl rfl, .inr (.inr ((rg3 .r14 rfl).trans ((hsv2 .r14 rfl).trans (rg1 .r14 rfl)))), trivial⟩
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
  have W2 := (ws.keep f1 rfl).keep sk2.1 rfl
  let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 (2 ^ (D - 10)), BitVec.ofNat 64 n, p]
  refine C.go hM2 hpc2 hr2 vI (A := aI) (g := g2) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), .inr (.inr (((hsv2 .rbx rfl).trans (rg1 .rbx rfl)).trans eN)), trivial⟩
    ⟨⟨rfl, .inl ⟨rfl, by decide, wv (by omega) (W2.get (o := 624) (v := n) (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, W2.get (o := 616) (v := p.toNat) (by simp)⟩⟩, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s3 h3 _ ↦ absurd ((and_same _).symm.trans ((is_eq h3.2.1.1).mpr rfl)) h0, fun s3 h3 _ ↦ ?_, fun s3 h3 hr3 ↦ ?_, trivial⟩
  · have := ofNat_inj64 (by omega) (by decide) ((and_same _).symm.trans ((is_eq h3.2.1.1).mpr rfl) : BitVec.ofNat 64 n = BitVec.ofNat 64 0)
    omega
  obtain ⟨hM3, f3, o3, fw3, rg3, -⟩ := C.end0 hM2 h3 noExtra rfl recFrame 8 rfl (by omega) limI (by decide +kernel) (by decide)
  have W3 : Ws m0 [(376, 2 ^ (D - 10)), (384, (reg s2.data .rax).toNat), (392, 2 ^ (D - 10))] s3.data := by
    have a1 := fw3 (o := 376) (v := .var 19) (by decide +kernel)
    have a2 := fw3 (o := 384) (v := .var 18) (by decide +kernel)
    have a3 := fw3 (o := 392) (v := .var 19) (by decide +kernel)
    have e : (Sym.eval (aI.envAt k g2 s2.data) (.var 19)).toNat = 2 ^ (D - 10) := nat64 (by omega)
    rw [e] at a1 a3
    exact .cons a1 (.cons a2 (.cons a3 .nil))
  have W4 : Ws m0 [(200, D - 10), (1912, 10), (376, 2 ^ (D - 10)), (384, (reg s2.data .rax).toNat), (392, 2 ^ (D - 10))] s3.data := ((W1.keep sk2.1 rfl).keep f3 rfl).append W3
  have o13 : OwnSame own st.data.dmem s3.data.dmem := (o1.trans sk2.2).trans (o3.sub fun _ hb ↦ List.mem_cons_of_mem _ hb)
  have f13 : FrSame m0 recFrame frN (frOf limH ++ frOf limI) st.data.dmem s3.data.dmem := by
    have := (f1.trans sk2.1).trans f3
    rwa [List.append_nil] at this
  have hys3 : ElemsAt UsizeEAt 32 s3.data.dmem p ys := ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.usizeEAt_local hys fun i hi ↦ Eqs.ofOwn o13 (.inr ⟨_, hp, rfl, by show 32 * ys.length ≤ 32 * n; rw [hl]⟩) i hi
  have hz0 : MarksAt s3.data.dmem (reg s2.data .rax) (2 ^ (D - 10)) (ys.take 0) := fun w hw ↦ by
    have e1 := Eqs.ofOwn o3 (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩) w hw
    have e2 := hzs w (by rw [List.length_replicate]; exact hw)
    rw [e1, e2, List.getElem_replicate]
    rfl
  refine marks_loop C h1 hp hno hl hn hpow hys3 (fun pv h ↦ hD2 ▸ hlt pv h) (Ws.cons (o := 944) (v := 10) ((W2.keep f3 rfl).get (by simp)) (Ws.cons (W3.get (by simp)) (Ws.cons (W3.get (by simp)) .nil)))
    (fun s4 hM4 sk4 hm4 r134 r124 hpc4 hr4 ↦ ?_) n (t := 0) (by omega) hn0 hM3 .refl hz0 (rg3 .rcx rfl) (rg3 .rdx rfl) ((rg3 .rax rfl).trans ?_) ((rg3 .r13 rfl).trans ((hsv2 .r13 rfl).trans (rg1 .r13 rfl))) ((rg3 .r12 rfl).trans ((hsv2 .r12 rfl).trans (rg1 .r12 rfl))) h3.2.2 hr3
  · have f14 := f13.trans sk4.1
    rw [List.append_nil] at f14
    exact cont s4 σ2 _ hM4 f14 (o13.trans sk4.2) hno (W4.keep sk4.1 rfl) hm4 r134 r124 hpc4 hr4
  · exact (shl_nat n (by decide : 5 < 64)).trans (by rw [Nat.mul_comm]; rfl)

end

#guard_axioms marks_loop
#guard_axioms marks_set

end

end ProverAsm.Whir.Rec.Sparse
