module

public import ProverAsm.Whir.Rec.Weights.DenseCalls
public import ProverAsm.Whir.Rec.Weights.DenseWalks
public import ProverX64V3Clmul.Whir.Open.Nums
import all ProverAsm.Whir.Rec.Weights.DenseWalks
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the inverses (x86-64)

- `has_put`, `has_stay`: a list of field elements in a held block over a walk's leaf that writes one of its words, or none.
- `inv_loop`: from directive 4729 to directive 4743 the code writes the inverse of each of the `N` values into the second buffer.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The number of a field element. -/
def kn (a : K) : Nat := a.lane.toNat

/-- The ranges of the frame that the setup writes up to the inverses. -/
def invL : List (Nat × Nat) := [(120, 136), (248, 256), (336, 360), (600, 608), (840, 848), (3136, 3144)]

end

public section

theorem kn_lt (a : K) : kn a < 2 ^ 64 := a.lane.toNat_lt

theorem kn_kOf (w : BitVec 64) : kn (ProverAsm.FieldE.kOf w) = w.toNat := rfl

theorem kOf_kn (a : K) : ProverAsm.FieldE.kOf (BitVec.ofNat 64 (kn a)) = a := by
  rw [show BitVec.ofNat 64 (kn a) = a.lane.toBitVec from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kn_lt a)]; rfl)]
  exact ProverAsm.FieldE.kOf_lane a

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {f : Nat} {W : BitVec 64 → Prop}

/-- **A list stays** where nothing of its block is written. -/
theorem has_stay (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {c : BitVec 64 × Nat} (hc : c ∈ own) {n : Nat} {F : Nat → Nat} (hn : 8 * n ≤ c.2)
    (h3 : ∀ q, ¬ scratchRet m0 S q → ¬ W q → m'.dmem.get? q = m.dmem.get? q) (hW : ∀ q, InRange c.1 c.2 q → ¬ W q) (h : Has n F c.1 m) : Has n F c.1 m' :=
  h.same fun i hi ↦ by
    have hq : InRange c.1 c.2 (c.1 + BitVec.ofNat 64 i) := inRange_lt' (Nat.lt_of_lt_of_le hi hn)
    exact h3 _ (hk.own_stk H hc hq) (hW _ hq)

/-- **Word `w` of a list is written.** -/
theorem has_put (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {c : BitVec 64 × Nat} (hc : c ∈ own) {n n' w v : Nat} {F F' : Nat → Nat} (hn : 8 * n' ≤ c.2)
    (h3 : ∀ q, ¬ scratchRet m0 S q → ¬ W q → m'.dmem.get? q = m.dmem.get? q) (hW : ∀ q, InRange c.1 c.2 q → W q → InRange (off c.1 (8 * w)) 8 q) (hw : w < n') (hv : WordAt m'.dmem (off c.1 (8 * w)) 8 v)
    (h : Has n F c.1 m) (ho : ∀ j < n', j ≠ w → j < n ∧ F' j = F j) (hv' : F' w = v) : Has n' F' c.1 m' := fun j hj ↦ by
  by_cases hjw : j = w
  · subst hjw
    rw [hv']
    exact hv.2
  · obtain ⟨h1, h2⟩ := ho j hj hjw
    rw [h2, ← h j h1]
    have hl := hk.la.2.2 _ (hk.own.live _ hc)
    have hcw : c.1.toNat + c.2 ≤ 2 ^ 64 := hl.2.1
    have hc64 : c.1.toNat + c.2 < 2 ^ 64 := hl.2.2.2.2.2
    refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_
    have e : c.1 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 (8 * j + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    have hq : InRange c.1 c.2 (c.1 + BitVec.ofNat 64 (8 * j + i)) := inRange_lt' (by omega)
    refine h3 _ (hk.own_stk H hc hq) fun hx ↦ ?_
    have hx := hW _ hq hx
    have e1 : (off c.1 (8 * w)).toNat = c.1.toNat + 8 * w := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)] at hx
    omega

end

section
variable [Host] {rt : Runtime} {S N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 : MachineState} {R : MachineState → Prop}

/-- **The loop of the inverses**, from the value `j` on: `c` the values' buffer, `b` the inverses'. -/
theorem inv_loop (hp : Placed recCode k) (hinv : InvTablesSpec N) (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ N) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hn : N + (recFrame + 8) ≤ S) {c b : BitVec 64 × Nat} (hc : c ∈ own) (hb : b ∈ own) (hne : c ≠ b) (hb1 : b ∉ own1) {q mu : Nat} (hqc : c.2 = 8 * q) (hqb : b.2 = 8 * q)
    (hq64 : 8 * q < 2 ^ 64) {G : Nat → K} {x12 : BitVec 64}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own [(248, 256)] st'.data → st'.pc = Host.addrOf (k + 4743) → reg st'.data .r15 = BitVec.ofNat 64 mu →
      reg st'.data .r12 = x12 → FrWord m0 248 b.1.toNat st'.data → Has q (fun j ↦ kn (G j)) c.1 st'.data → Has q (fun j ↦ kn (G j)⁻¹) b.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + u = q → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own [(248, 256)] st.data → st.pc = Host.addrOf (k + 4729) →
      Reaches s0 st → FrWord m0 600 mu st.data → reg st.data .rbx = BitVec.ofNat 64 j → reg st.data .r13 = BitVec.ofNat 64 q → reg st.data .r14 = c.1 → reg st.data .r15 = b.1 → reg st.data .r12 = x12 →
      Has q (fun j ↦ kn (G j)) c.1 st.data → Has j (fun j ↦ kn (G j)⁻¹) b.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr w600 rbx r13 r14 r15 r12 hG hB
    have ea : ∀ {p : BitVec 64}, BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off p (8 * j) + BitVec.ofInt 64 0 := fun {p} ↦ by
      rw [mulN, addP, ofInt0, Nat.mul_comm]
    -- The inverse is in RAX.
    have put : ∀ {st : MachineState} {w : BitVec 64}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own [(248, 256)] st.data → st.pc = Host.addrOf (k + 4724) →
        Reaches s0 st → FrWord m0 600 mu st.data → reg st.data .rax = w → w.toNat = kn (G j)⁻¹ → reg st.data .rbx = BitVec.ofNat 64 j → reg st.data .r13 = BitVec.ofNat 64 q → reg st.data .r14 = c.1 →
        reg st.data .r15 = b.1 → reg st.data .r12 = x12 → Has q (fun j ↦ kn (G j)) c.1 st.data → Has j (fun j ↦ kn (G j)⁻¹) b.1 st.data → Eventually (step1 Host.exe) R st := by
      intro st w hM hpc hr w600 rax hw rbx r13 r14 r15 r12 hG hB
      have hk := hM.kept
      have hEx := extra_one H hk hb (o := 8 * j) (n := 8) (by decide) (by omega)
      let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 j, w, c.1, BitVec.ofNat 64 q, b.1, 0, BitVec.ofNat 64 mu, off b.1 (8 * j)]
      have hA : WideAt m0 recFrame [(off b.1 (8 * j), 8)] atJ g := rfl
      have ec : ∀ {x : Bool}, CmpOp.apply .eq .W64 (BitVec.ofNat 64 q) (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) = x → x = decide (q = j + 1) := fun h ↦ by
        rw [← h, ProverAsm.Commit.X64.Keep.add_nat]
        exact ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)
      have leaf : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atJ.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [(0, 256, 264), (1, 0, 8)] = true →
          hasWord atJ lf.S 1 0 (.var 19) = true → Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own [(248, 256)] st'.data ∧
            Has q (fun j ↦ kn (G j)) c.1 st'.data ∧ Has (j + 1) (fun j ↦ kn (G j)⁻¹) b.1 st'.data := by
        intro lf st' hl h1 h2 h3
        have hp1 := part H hk hb (o := 8 * j) (n := 8) (by omega)
        obtain ⟨hM', -⟩ := seg_leaf H hAr hS hk hA hEx hM.sub hl (f' := recFrame) (o := 8) h1 (by omega) h2 fun p hp' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl
          · exact .inl ⟨rfl, by decide⟩
          · exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, b, hb, hb1, hp1.2.2.1⟩
        obtain ⟨-, -, hw3⟩ := wide_leaf H hAr hk (by decide) hS hA hEx hl h1 (by omega : 8 + recFrame = recFrame + 8) h2 fun p hp' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl
          · exact .inl ⟨rfl, by decide⟩
          · exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, fun q hq ↦ .inr ⟨b, hb, hp1.2.2.1 q hq⟩⟩
        have hw3 : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (off b.1 (8 * j)) 8 x → st'.data.dmem.get? x = st.data.dmem.get? x := fun x hx hn ↦ hw3 x hx fun p hp' i r e1 e2 hh ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl
          · exact absurd e1 (by show ¬ (0 = i + 1); omega)
          · obtain rfl : i = 0 := by have : 1 = i + 1 := e1; omega
            obtain rfl : (off b.1 (8 * j), 8) = r := Option.some.inj e2
            exact hn ((inRange_iff hp1.2.1).mpr (by simpa using hh))
        have hv := wide_word hA hl (i := 0) (o := 0) (v := .var 19) h3 rfl
        rw [BitVec.add_zero] at hv
        refine ⟨(hM.trans_keep hM').norm (by decide), has_stay H hk hc (by omega) hw3 (fun x hx hx' ↦ ?_) hG, has_put H hk hb (w := j) (by omega) hw3 (fun _ _ h ↦ h) (by omega) hv hB (fun i hi hne ↦ ⟨by omega, rfl⟩) hw.symm⟩
        exact hne (live_eq hk.la (hk.own.live _ hc) (hk.own.live _ hb) hx (hp1.2.2.1 x hx'))
      refine seg_walk H hS hp hk wJ hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
        (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
      · simp only [atJ, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr rax)
        · exact .inr (.inr rbx)
        · exact .inr (.inr r13)
        · exact .inr (.inr r14)
        · exact .inr (.inr r15)
      · simp only [atJ, List.mem_cons, List.not_mem_nil, or_false] at hw'
        subst hw'
        exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w600⟩⟩
      · simp only [atJ, List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        exact ⟨0, _, rfl, rfl, ea⟩
      · have e := of_decide_eq_true (ec hl.2.1.1).symm
        obtain ⟨h1, h2, h3⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
        refine cont s1 h1 hl.2.2 (hl.1.regs .r15 (.var 24) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ?_ h2 (e ▸ h3) hr1
        exact wide_fr hA hl (o := 248) (v := .var 22) (by decide +kernel)
      · have e := of_decide_eq_false (ec hl.2.1.1).symm
        obtain ⟨h1, h2, h3⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
        have w6 : FrWord m0 600 mu s1.data := by
          have := wide_fr hA hl (o := 600) (v := .var 24) (by decide +kernel)
          rwa [show ((Sym.var 24).eval (atJ.envAt k g st.data)).toNat = mu from nat64 (w600.2 ▸ wordOf_lt _ _)] at this
        refine ih (j + 1) (by omega) (by omega) h1 hl.2.2 hr1 w6 ?_ ((hl.1.regs .r13 (.var 21) rfl).trans rfl) (hl.1.regs .r14 (.var 20) rfl) (hl.1.regs .r15 (.var 22) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) h2 h3
        exact (hl.1.regs .rbx (.bin .add .W64 (.var 18) (.lit 1)) rfl).trans (ProverAsm.Commit.X64.Keep.add_nat _ _)
    -- The value.
    have hk := hM.kept
    have hE1 := extra_one H hk hc (o := 8 * j) (n := 8) (by decide) (by omega)
    have hE2 := extra_one H hk hb (o := 8 * j) (n := 8) (by decide) (by omega)
    have hEx := hE1.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact parts_apart H hk hc hb hne (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) (by omega) (by omega)
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 j, 0, c.1, BitVec.ofNat 64 q, b.1, off c.1 (8 * j), BitVec.ofNat 64 mu, off b.1 (8 * j)]
    have hA : WideAt m0 recFrame [(off c.1 (8 * j), 8), (off b.1 (8 * j), 8)] atI g := rfl
    have ev : (Sym.load 1 0 8).eval (atI.envAt k g st.data) = BitVec.ofNat 64 (kn (G j)) := by
      have hv := hG j (by omega)
      dsimp only at hv
      rw [← hv]
      exact load_num (by rw [wide_base' hA (i := 0) rfl, BitVec.add_zero])
    have keep : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atI.envAt k g st.data) k st' → ∀ {o f' : Nat}, lf.S.reg .rsp = some (.ptr 0 (o : Nat)) → o + f' = recFrame + 8 → writesWithin lf.S [(0, 0, 8)] = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 f' σ' lines' own [(248, 256)] st'.data ∧ Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own f' σ' lines' own [] st'.data := by
      intro lf st' hl o f' h1 ho h2
      obtain ⟨hM', -⟩ := seg_leaf (own1 := own) H hAr hS hk hA hEx (fun _ h ↦ h) hl h1 ho h2 fun p hp' ↦ by
        obtain rfl := List.mem_singleton.mp hp'
        exact .inl ⟨rfl, by decide⟩
      exact ⟨(hM.trans_keep (hM'.less hM.sub)).norm (by decide), hM'.norm (by decide)⟩
    have hasK : ∀ {f' : Nat} {st' : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own f' σ' lines' own [] st'.data →
        Has q (fun j ↦ kn (G j)) c.1 st'.data ∧ Has j (fun j ↦ kn (G j)⁻¹) b.1 st'.data ∧ FrWord m0 600 mu st'.data := fun h ↦
      ⟨hG.same fun i hi ↦ h.same _ hc _ (inRange_lt' (by omega)), hB.same fun i hi ↦ h.same _ hb _ (inRange_lt' (by omega)), h.word w600 (by decide) (by decide)⟩
    refine seg_walk H hS hp hk wI hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
    · simp only [atI, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rbx)
      · exact .inr (.inr r13)
      · exact .inr (.inr r14)
      · exact .inr (.inr r15)
    · simp only [atI, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w600⟩⟩
    · simp only [atI, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact ⟨0, _, rfl, rfl, ea⟩
      · exact ⟨1, _, rfl, rfl, ea⟩
    · -- The value is zero.
      have e : (Sym.load 1 0 8).eval (atI.envAt k g st.data) = 0 := by
        have h := hl.2.1.1
        have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval (atI.envAt k g st.data)) ((Sym.load 1 0 8).eval (atI.envAt k g st.data))) (BitVec.ofNat 64 0) = true := h
        rw [show ∀ x : BitVec 64, BinOp.apply .and .W64 x x = x from fun x ↦ by simp [BinOp.apply, ext_W64, low_W64]] at h
        exact (is_eq h).mpr rfl
      have h0 : G j = 0 := by
        rw [ev] at e
        have := kOf_kn (G j)
        rw [e] at this
        exact this.symm
      obtain ⟨h1, h2⟩ := keep hl (o := 8) (f' := recFrame) rfl (by omega) (by decide +kernel)
      obtain ⟨h3, h4, h5⟩ := hasK h2
      refine put h1 hl.2.2 hr1 h5 (hl.1.regs .rax (.lit 0) rfl) ?_ (hl.1.regs .rbx (.var 18) rfl) (hl.1.regs .r13 (.var 21) rfl) (hl.1.regs .r14 (.var 20) rfl) (hl.1.regs .r15 (.var 22) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) h3 h4
      rw [h0, inv_zero]
      rfl
    · -- It is inverted.
      obtain ⟨h1, h2⟩ := keep hl (o := 0) (f' := recFrame + 8) rfl (by omega) (by decide +kernel)
      refine inv_mid hinv hN hE hI htb h2 hn hl.2.2.1 hr1 fun s2 hM2 hpc2 hsv hax hr2 ↦ ?_
      have hpc2 := hpc2.trans hl.2.2.2
      obtain ⟨h3, h4, h5⟩ := hasK hM2
      have hM3 := (hM.trans_keep (hM2.less hM.sub)).norm (L' := [(248, 256)]) (by decide)
      have hA2 : WideAt m0 recFrame [] atK (gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) := rfl
      have hE0 : Extra S m0 s2.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
      have rr : ∀ r, calleeSaved r = true → ∀ {v : Sym}, wI.S1.reg r = some v → reg s2.data r = v.eval (atI.envAt k g st.data) := fun r hr v h ↦ (hsv r hr).trans (hl.1.regs r v h)
      refine seg_walk H hS hp hM3.kept wK hA2 hE0 hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
        (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
      · obtain rfl := List.mem_singleton.mp hp'
        exact .inl rfl
      obtain ⟨hM4, -⟩ := seg_leaf (own1 := own) H hAr hS hM3.kept hA2 hE0 (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
      have same3 : ∀ {n : Nat} {F : Nat → Nat} {c' : BitVec 64 × Nat}, c' ∈ own → 8 * n ≤ c'.2 → Has n F c'.1 s2.data → Has n F c'.1 s3.data := fun hc' hn' h ↦ h.same fun i hi ↦ hM4.same _ hc' _ (inRange_lt' (by omega))
      have r3 : ∀ r, r ≠ .rsp → reg s3.data r = reg s2.data r := fun r hr ↦ hl3.1.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr)
      refine put ((hM3.trans_keep (hM4.less hM3.sub)).norm (by decide)) hl3.2.2 hr3 (hM4.word h5 (by decide) (by decide)) ((r3 .rax (by decide)).trans hax) ?_ ((r3 .rbx (by decide)).trans (rr .rbx rfl rfl)) ((r3 .r13 (by decide)).trans (rr .r13 rfl rfl))
        ((r3 .r14 (by decide)).trans (rr .r14 rfl rfl)) ((r3 .r15 (by decide)).trans (rr .r15 rfl rfl)) (((r3 .r12 (by decide)).trans (rr .r12 rfl (v := .reg .r12) rfl)).trans r12) (same3 hc (by omega) h3) (same3 hb (by omega) h4)
      rw [show reg s1.data .rdi = _ from hl.1.regs .rdi (.load 1 0 8) rfl, ev, ← kn_kOf, ProverAsm.FieldE.kOf_inv64, kOf_kn]

end

end

end ProverAsm.Whir.Rec.Weights
