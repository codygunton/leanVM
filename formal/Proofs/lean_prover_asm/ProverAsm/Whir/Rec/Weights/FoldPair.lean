module

public import ProverAsm.Whir.Rec.Weights.FoldKit
public import ProverAsm.Whir.Rec.Weights.FoldWalks
public import ProverAsm.Whir.Rec.Kit.Entry
public import ProverAsm.Whir.Rec.Rounds.State
import all ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Whir.Rec.Kit.Slot
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The folded rows: one fold of a row's copy, in place

`pair_loop` (4495): from the pair `i` of the fold, scalars `2 i` and `2 i + 1` of the copy give scalar `i`, until all `w` pairs are done. The values need no proof, as no later cut names them.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The values of a template's variables: 17 the frame's region, 18 on those of `vs`, 100 on the lanes of the vector registers `rs`. -/
def gv (m : MachineData) (rs : List RegMm) (b : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  if j = 17 then b else if j < 100 then vs.getD (j - 18) 0 else lane64 (m.zmms.get512 (rs.getD ((j - 100) / 8) .mm0)) ((j - 100) % 8)

/-- The states of a pair's leaves, the first pair's (`x`) or another's. -/
def sP (x : Bool) (i : Nat) : SState := match x, i with
  | true, 0 => w7t.S0 | true, 1 => w7t.S1 | true, _ => w7t.S2
  | false, 0 => w7f.S0 | false, 1 => w7f.S1 | false, _ => w7f.S2

/-- The bytes folded before the pair, and after it. -/
def r9P (x : Bool) : Sym := if x then .lit 0 else .var 22
def r9N (x : Bool) : Sym := if x then .lit 24 else .bin .add .W64 (.lit 24) (.var 22)

theorem w7_run (x : Bool) : run recCode jt cuts (at7 x).i (at7 x).S = some [⟨[(.cmp .eq .W64 (.var 23) (r9P x), true)], sP x 0, .at 8992⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 24) (r9N x)), true), (.cmp .eq .W64 (.var 23) (r9P x), false)], sP x 1, .at 4495⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 25) (.var 26)), true), (.not (.cmp .eq .W64 (.var 24) (r9N x)), false), (.cmp .eq .W64 (.var 23) (r9P x), false)], sP x 2, .at 4474⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 25) (.var 26)), false), (.not (.cmp .eq .W64 (.var 24) (r9N x)), false), (.cmp .eq .W64 (.var 23) (r9P x), false)], sP x 3, .at 4429⟩] := by
  cases x
  · exact w7f
  · exact w7t

theorem w7_ok : ∀ x : Bool, ∀ i ∈ [1, 2, 3], (writesWithin (sP x i) [(if x then 2 else 3, 0, 24)] && (sP x i).reg .rsp == some (.ptr 0 (8 : Nat)) && (sP x i).reg .r12 == some (.var 21) && (sP x i).reg .r13 == some (.reg .r13) &&
    (sP x i).reg .r14 == some (.var 26) && (sP x i).reg .rax == some (.var 25) && (sP x i).reg .rcx == some (.var 27) && (sP x i).reg .r8 == some (.var 23) &&
    (sP x i).reg .r9 == some (r9N x) && (sP x i).reg .rdx == some (if i = 1 then .var 24 else .var 25) && (i == 1 || (sP x i).reg .rsi == some (.var 27))) = true := by decide +kernel

end

public section

theorem mulN (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

theorem addP (p : BitVec 64) (n : Nat) : BinOp.apply .add .W64 p (BitVec.ofNat 64 n) = off p n := by
  simp only [BinOp.apply, low_W64, ext_W64, off]

theorem ofInt0 (p : BitVec 64) : p + BitVec.ofInt 64 0 = p := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem off0 (p : BitVec 64) : off p 0 = p := BitVec.add_zero p

theorem not_eq {a b : BitVec 64} {c : Bool} (h : (!CmpOp.apply .eq .W64 a b) = c) : (a = b) ↔ c = false := by
  subst h
  simp [CmpOp.apply, low_W64]

theorem is_eq {a b : BitVec 64} {c : Bool} (h : CmpOp.apply .eq .W64 a b = c) : (a = b) ↔ c = true := by
  subst h
  simp [CmpOp.apply, low_W64]

theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [nat64 ha, nat64 hb] at this

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k f : Nat} {m : MachineData}

/-- **The shuffle's table**, as a region that a walk reads. -/
theorem shuffle_region (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hf : 8 ≤ f) (hfS : f ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) :
    Extra S m0 m [(addrOf ".LCPI660_0", 16)] ∧ (addrOf ".LCPI660_0").toNat % 16 = 0 ∧ ∀ c ∈ own, ∀ o n, 0 < n → o + n ≤ c.2 → Apart (addrOf ".LCPI660_0") 16 (off c.1 o) n := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  obtain ⟨⟨-, h1⟩, -, h2, -⟩ := htab (".LCPI660_0", shuffleA) (List.mem_append_left _ List.mem_cons_self)
  have hro : (addrOf ".LCPI660_0", 16) ∈ readOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI660_0", shuffleA), List.mem_append_left _ List.mem_cons_self, rfl⟩))
  have h2 : NoWrap (addrOf ".LCPI660_0") 16 := h2
  have hin : ∀ q, InRange (addrOf ".LCPI660_0") 16 q → InRegions readOnly q := fun q hq ↦ ⟨_, hro, hq⟩
  refine ⟨⟨fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨fun i hi ↦ (R.now H hk (hin _ (inRange_lt' hi))).2.1, h2, Nat.succ_pos _⟩, fun r hr q hq ↦ ?_, List.pairwise_singleton _ _⟩, h1, fun c hc o n hn ho ↦ ?_⟩
  · rw [List.mem_singleton.mp hr] at hq
    exact (R.now H hk (hin q hq)).2.2.2.2.2
  · obtain ⟨-, h3, h4, -⟩ := part H hk hc ho
    exact Fragment.apart_of_disjoint (by decide) hn h2 h3 fun q hq hq' ↦ (ro_region (n := 0) H R hk hf (by omega) (hin q hq)).2.2.2 ⟨c, hc, h4 q hq'⟩

variable {st s0 : MachineState} {L : List (Nat × Nat)}

/-- **The pairs of a fold**, from the pair `i`, with `c` the copy, `w` pairs, `x25` the next challenge and `x26` the challenges' end. -/
theorem pair_loop (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    {c : BitVec 64 × Nat} (hc : c ∈ own) (hn : c ∉ own1) {w : Nat} (hw : 48 * w ≤ c.2) (hw64 : 48 * w < 2 ^ 64) {x25 x26 x13 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st'.data → st'.pc = Host.addrOf (k + if x25 = x26 then 4429 else 4474) →
      reg st'.data .rdx = x25 → reg st'.data .rsi = BitVec.ofNat 64 w → reg st'.data .r12 = c.1 → reg st'.data .r13 = x13 → reg st'.data .r14 = x26 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat), i + u = w → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st.data → st.pc = Host.addrOf (k + 4495) → Reaches s0 st →
      reg st.data .r12 = c.1 → reg st.data .r9 = BitVec.ofNat 64 (24 * i) → reg st.data .r8 = BitVec.ofNat 64 (24 * w) → reg st.data .rdx = BitVec.ofNat 64 (24 * w) → reg st.data .rax = x25 →
      reg st.data .r14 = x26 → reg st.data .rcx = BitVec.ofNat 64 w → reg st.data .r13 = x13 → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro i _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro i hiu _ st hM hpc hr r12 r9 r8 rdx rax r14 rcx r13
    have hk := hM.kept
    obtain ⟨e1, e2, e3⟩ := shuffle_region hE hI htb (by decide) (Nat.le_trans (by decide) hS) hk
    obtain ⟨x, hx⟩ : ∃ x, x = decide (i = 0) := ⟨_, rfl⟩
    set es : List (BitVec 64 × Nat) := (addrOf ".LCPI660_0", 16) :: (off c.1 (48 * i), 48) :: if x then [] else [(off c.1 (24 * i), 24)] with hes
    set g := gv st.data [.mm0, .mm1, .mm2] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [addrOf ".LCPI660_0", off c.1 (48 * i), off c.1 (24 * i), c.1, BitVec.ofNat 64 (24 * i), BitVec.ofNat 64 (24 * w),
      BitVec.ofNat 64 (24 * w), x25, x26, BitVec.ofNat 64 w] with hg
    have hA : WideAt m0 recFrame es (at7 x) g := by
      rw [hes, hg]
      cases x <;> rfl
    have s1 := extra_one H hk hc (o := 48 * i) (n := 48) (Nat.succ_pos _) (by omega)
    have hEx : Extra S m0 st.data es := by
      rw [hes]
      cases hxx : x
      · refine e1.cons (s1.cons (extra_one H hk hc (o := 24 * i) (n := 24) (Nat.succ_pos _) (by omega)) fun r' hr' ↦ ?_) fun r' hr' ↦ ?_
        · have h0 : i ≠ 0 := by rw [hxx] at hx; exact of_decide_eq_false hx.symm
          obtain rfl := List.mem_singleton.mp hr'
          exact (part_apart hk hc (by omega) (by omega)).symm
        · simp only [List.mem_cons, Bool.false_eq_true, ite_false, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl
          · exact e3 c hc _ _ (Nat.succ_pos _) (by omega)
          · exact e3 c hc _ _ (Nat.succ_pos _) (by omega)
      · refine e1.cons s1 fun r' hr' ↦ ?_
        obtain rfl := List.mem_singleton.mp hr'
        exact e3 c hc _ _ (Nat.succ_pos _) (by omega)
    have h9P : (r9P x).eval ((at7 x).envAt k g st.data) = BitVec.ofNat 64 (24 * i) := by
      cases hxx : x
      · rfl
      · rw [hxx] at hx
        rw [of_decide_eq_true hx.symm]
        rfl
    have h9N : (r9N x).eval ((at7 x).envAt k g st.data) = BitVec.ofNat 64 (24 * (i + 1)) := by
      cases hxx : x
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * i)) = _
        rw [ProverAsm.Commit.X64.Keep.add_nat]
        congr 1
        omega
      · rw [hxx] at hx
        rw [of_decide_eq_true hx.symm]
        rfl
    have ev : ∀ j, ((Sym.var j).eval ((at7 x).envAt k g st.data)) = g j := fun _ ↦ rfl
    -- A leaf after the pair.
    have key : ∀ j ∈ [1, 2, 3], ∀ {cs : List (SBool × Bool)} {i1 : Nat} {st' : MachineState}, (⟨cs, sP x j, .at i1⟩ : Leaf).Holds ((at7 x).envAt k g st.data) k st' →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st'.data ∧ reg st'.data .r12 = c.1 ∧ reg st'.data .r13 = x13 ∧ reg st'.data .r14 = x26 ∧
          reg st'.data .rax = x25 ∧ reg st'.data .rcx = BitVec.ofNat 64 w ∧ reg st'.data .r8 = BitVec.ofNat 64 (24 * w) ∧ reg st'.data .r9 = BitVec.ofNat 64 (24 * (i + 1)) ∧
          (j = 1 → reg st'.data .rdx = BitVec.ofNat 64 (24 * w)) ∧ (j ≠ 1 → reg st'.data .rdx = x25 ∧ reg st'.data .rsi = BitVec.ofNat 64 w) := by
      intro j hj cs i1 st' hl
      have ok := w7_ok x j hj
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, o11⟩ := ok
      obtain ⟨hM', -, rg, -⟩ := seg_leaf H hAr hS hk hA hEx hM.sub hl (f' := recFrame) (o := 8) o2 (by omega) o1 fun p hp' ↦ by
        obtain rfl := List.mem_singleton.mp hp'
        refine .inr ?_
        cases hxx : x
        · exact ⟨2, (off c.1 (24 * i), 24), rfl, by rw [hes, hxx]; rfl, Nat.le_refl _, c, hc, hn, (part H hk hc (by omega)).2.2.1⟩
        · exact ⟨1, (off c.1 (48 * i), 48), rfl, by rw [hes, hxx]; rfl, (by decide : (24 : Nat) ≤ 48), c, hc, hn, (part H hk hc (by omega)).2.2.1⟩
      have hz : frOf [(if x then 2 else 3, 0, 24)] = [] := by cases x <;> rfl
      rw [hz] at hM'
      have hM2 := hM.trans_keep hM'
      rw [List.append_nil] at hM2
      refine ⟨hM2, rg _ o3, (rg _ o4).trans r13, rg _ o5, rg _ o6, rg _ o7, rg _ o8, (rg _ o9).trans h9N, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
      · rw [ite_eq_left h1] at o10
        exact rg _ o10
      · rw [ite_eq_right h1] at o10
        exact ⟨rg _ o10, rg _ (o11.resolve_left h1)⟩
    refine seg_walk H hS hp hk (w7_run x) hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, trivial, trivial⟩ hr
      ⟨fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    · simp only [at7, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr r12)
      · exact .inr (.inr (r9.trans h9P.symm))
      · exact .inr (.inr r8)
      · exact .inr (.inr rdx)
      · exact .inr (.inr rax)
      · exact .inr (.inr r14)
      · exact .inr (.inr rcx)
    · exact absurd hw' List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨0, _, rfl, rfl, rfl⟩
    · have al : ∀ n, BinOp.apply .add .W64 c.1 (BitVec.ofNat 64 n) = off c.1 n + BitVec.ofInt 64 0 := fun n ↦ by rw [ofInt0, addP]
      cases hxx : x
      · simp only [at7, hxx, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · refine ⟨1, _, rfl, rfl, ?_⟩
          show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (24 * i)) (BitVec.ofNat 64 2)) = _
          rw [mulN, al, show 24 * i * 2 = 48 * i by omega]
        · refine ⟨2, (off c.1 (24 * i), 24), rfl, by rw [hes, hxx]; rfl, al _⟩
      · simp only [at7, hxx, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        refine ⟨1, _, rfl, rfl, ?_⟩
        show c.1 = off c.1 (48 * i) + BitVec.ofInt 64 0
        rw [hxx] at hx
        rw [of_decide_eq_true hx.symm, ofInt0]
        exact (off0 _).symm
    · intro j hj
      have hj : j < 8 := Nat.lt_of_mul_lt_mul_left (a := 64) (show 64 * j < 64 * 8 from hj)
      simp only [at7, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;> (interval_cases j <;> rfl)
    · obtain rfl := List.mem_singleton.mp hp'
      show (BinOp.apply .and .W64 (((at7 x).envAt k g st.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [wide_base' (i := 0) hA rfl, ofInt0, and_15, e2]
      decide
    · exfalso
      have h1 := hl.2.1.1
      have h1 := (is_eq h1).mpr rfl
      rw [h9P] at h1
      have := ofNat_inj64 (a := 24 * w) (b := 24 * i) (by omega) (by omega) (show BitVec.ofNat 64 (24 * w) = _ from h1)
      omega
    · obtain ⟨hM', a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := key 1 (by decide) hl
      have h1 : ¬ BitVec.ofNat 64 (24 * w) = (r9N x).eval ((at7 x).envAt k g st.data) := fun h ↦ Bool.false_ne_true (show false = true from ((not_eq hl.2.1.1).mp h).symm)
      rw [h9N] at h1
      have hu : 0 < u := by
        refine Nat.pos_of_ne_zero fun h0 ↦ h1 ?_
        show BitVec.ofNat 64 (24 * w) = _
        rw [show i + 1 = w by omega]
      exact ih (i + 1) (by omega) hu hM' hl.2.2 hr' a1 a7 a6 (a8 rfl) a4 a3 a5 a2
    · obtain ⟨hM', a1, a2, a3, -, -, -, -, -, a9⟩ := key 2 (by decide) hl
      have h1 : ¬ x25 = x26 := fun h ↦ Bool.false_ne_true (show false = true from ((not_eq hl.2.1.1).mp h).symm)
      obtain ⟨b1, b2⟩ := a9 (by decide)
      exact cont st' hM' (by rw [ite_eq_right h1]; exact hl.2.2) b1 b2 a1 a2 a3 hr'
    · obtain ⟨hM', a1, a2, a3, -, -, -, -, -, a9⟩ := key 3 (by decide) hl
      have h1 : x25 = x26 := (not_eq hl.2.1.1).mpr rfl
      obtain ⟨b1, b2⟩ := a9 (by decide)
      exact cont st' hM' (by rw [ite_eq_left h1]; exact hl.2.2) b1 b2 a1 a2 a3 hr'

end

#guard_axioms pair_loop

end

end ProverAsm.Whir.Rec.Weights
