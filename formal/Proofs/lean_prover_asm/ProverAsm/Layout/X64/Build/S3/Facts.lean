module

public import ProverAsm.Layout.X64.Build.S3.Wins
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.S3.Kp

/-!
# The facts along S3's windows (x86-64)

- `PW X k`: the facts with `q_keccak`'s first `k` spare slots handed out, `X` said of the number of its slots.
- `wins_edge`: a walk that writes the frame, `IN_TASK` and the windows, to the facts with the windows that the leaf
leaves (`winsLeaf`).
- `steps_fit`: `50 · steps` words' slots do not overflow, as the `36` output words' buffers are apart.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **The facts of S3's windows**, `k` spare slots handed out; `X` says more of `q_keccak`'s window and of the number
of its spare slots. -/
def PW [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (X : (Nat → BitVec 64) → Win → Prop) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ ∃ b wins,
    splitStack (bufs0 (g 94).toNat (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧ wins.size = nCols ∧
    qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len ∧ k ≤ nSp (stepsOf a) (wins.getD 5 Win.empty) ∧
    g 204 = g 95 + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off) ∧ X g (wins.getD 5 Win.empty) ∧
    ∃ σ ba, PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ d ∧
      BufMem σ0 m0 a g ba b (winsK (stepsOf a) (wins.getD 5 Win.empty) (winsV (stepsOf a) wins) k) σ d

/-- In the loop at slot `k`: a slot is left, the words left, the next slot's address. -/
def XL (a : BuildArgs) (k : Nat) (g : Nat → BitVec 64) (qk : Win) : Prop :=
  k < nSp (stepsOf a) qk ∧ (g 202).toNat = (nSp (stepsOf a) qk - k) * stepsOf a ∧
    g 203 = g 204 + BitVec.ofNat 64 (8 * (qkeccakSlots * stepsOf a + k * stepsOf a))

end

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
      {st st1 : MachineState} {q : BitVec 64}
  {b : Bufs} {ba : BufAddrs} {wins wins' : Array Win}

/-- **What S3's walks write.** -/
theorem inLim3 (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hA : AtT k m0 A P g st)
    (hrs : A.rs = rsE)
    (h56 : g 56 = tb + addrOf inTaskDtpoffLabel) (hq : InLim (A.envAt k g st.data) lim3 q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (g 173) (16 * nCols) q := by
  obtain ⟨x, hx, b, n, hb, h1, h2⟩ := hq
  rcases (show x ∈ limF ∨ x = (rWin, 0, 16 * nCols) by
    simp only [lim3, limF, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto) with hx | rfl
  · exact (inLimF h hA (by rw [hrs]; rfl) (by rw [hrs]; rfl) h56 ⟨x, hx, b, n, hb, h1, h2⟩).imp_right .inl
  · refine .inr (.inr ?_)
    have hb' : (A.regions g)[23]? = some (b, n) := hb
    rw [Cut.regions_get, hrs] at hb'
    have hb' : some (g 173, 16 * nCols) = some (b, n) := hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hnw := hA.wf.noWrap rWin _ _ hb
    rw [Sym.inRange_iff hnw]
    simp only at h1 h2
    omega

/-- **From a cut to a leaf**, the windows changed as the leaf says: column `c`'s two words are `f c`, those of
`wins'`, or were not written and `wins'` has the window of `wins`. -/
theorem wins_edge (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT k m0 A P g st)
    (hrs : A.rs = rsE)
    (hB : BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    (hP : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ st.data)
    (hb : BufMem σ0 m0 a g ba b wins σ st.data) (hq : b.q.size = (g 94).toNat) {L : SState} (hm : Match (A.envAt k g st.data) L st1.data)
    (hw : writesWithin L lim3 = true)
    (he : ∀ j < 200, g' j = g j) {f : Nat → Option (Sym × Sym)} (hf : winsLeaf L f = true) (hs : wins'.size = nCols)
    (hc : ∀ c < nCols, match f c with
      | some (p, n) => (n.eval (A.envAt k g st.data)).toNat = (wins'.getD c Win.empty).len ∧
          ((wins'.getD c Win.empty).len ≠ 0 →
          p.eval (A.envAt k g st.data) = ba.at (wins'.getD c Win.empty).buf + BitVec.ofNat 64
              (8 * (wins'.getD c Win.empty).off))
      | none => wins'.getD c Win.empty = wins.getD c Win.empty) :
    BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g' st1.data ∧
      PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
          (fun _ ↦ False) σ st1.data ∧
      BufMem σ0 m0 a g' ba b wins' σ st1.data ∧ Kp g st.data.dmem g' st1.data.dmem := by
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hwm : (g 173, 16 * nCols) ∈ blocksE g ba b := by simp [blocksE]
  have hW : ∀ q, InLim (A.envAt k g st.data) lim3 q → Own S σ0 T sc [] (fun _ ↦ False) (tb + addrOf inTaskDtpoffLabel)
      m0 σ q := fun q hq ↦ by
    rcases inLim3 h hA hrs h56 hq with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · obtain ⟨b1, b2, -⟩ := hb.byte hwm hx
      exact .inr (.inr (.inr (.inr ⟨_, b1, hx, looseF_own b2⟩)))
  have hP1 := hP.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hso hW
  have hsame : ∀ x ∈ blocksE g ba b, x ≠ (g 173, 16 * nCols) → ∀ q, InRange x.1 x.2 q → st1.data.dmem.get? q =
      st.data.dmem.get? q :=
    fun x hx hne q hq ↦ hso q fun hl ↦ by
      have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
          (hb.byte hx hq).2.1)
      rcases inLim3 h hA hrs h56 hl with hy | hy | hy
      · exact hlo.1 hy
      · exact hlo.2.1 hy
      · have hsym : ∀ {x y : BitVec 64 × Nat}, BlockApart x y → BlockApart y x := fun h q h1 h2 ↦ h q h2 h1
        have : Std.Symm BlockApart := ⟨fun _ _ ↦ hsym⟩
        exact hb.apart.forall hx hwm hne q hq hy
  refine ⟨hB.keep he hm.df fun q hq ↦ hsame (gbOf g) (by simp [blocksE]) ?_ q hq, hP1,
    hb.keep he (fun x hx h0 ↦ ⟨(hb.fresh x hx h0).1, fun i hi ↦ hk _ ((hb.fresh x hx h0).2.2.1 i hi)⟩) hsame ?_, hb.kp hq he hsame⟩
  · intro hg
    refine (List.pairwise_cons.1 hb.apart).1 (g 173, 16 * nCols) (by simp) (g 173) ?_ (by simp [InRange, nCols])
    rw [hg]
    simp [InRange, nCols]
  · refine winsAt_of hs fun c hcn ↦ ?_
    have hreg : (A.envAt k g st.data).regions[rWin]? = some (g 173, 16 * nCols) := by
      show (A.regions g)[23]? = _
      rw [Cut.regions_get, hrs]
      rfl
    have hbase : (A.envAt k g st.data).base rWin = g 173 := Env.base_eq hreg
    have w1 := leaf_word hm hA.wf hreg (o := 16 * c) (by omega)
    have w2 := leaf_word hm hA.wf hreg (o := 16 * c + 8) (by omega)
    have hfc := List.all_eq_true.1 hf c (List.mem_range.2 hcn)
    have hcc := hc c hcn
    refine ⟨_, _, w1, w2, ?_⟩
    cases hfe : f c with
    | some pn =>
      obtain ⟨p, n⟩ := pn
      rw [hfe] at hfc hcc
      simp only [Bool.and_eq_true, beq_iff_eq] at hfc
      rw [hfc.1, hfc.2]
      exact hcc
    | none =>
      rw [hfe] at hfc hcc
      simp only [Bool.and_eq_true, beq_iff_eq] at hfc
      obtain ⟨v1, v2, v3⟩ := WinsAt.get hb.wins hcn
      have hcc : wins'.getD c Win.empty = wins.getD c Win.empty := hcc
      rw [hfc.1, hfc.2, hcc]
      constructor
      · have : (Sym.load rWin (16 * c + 8) 8).eval (A.envAt k g st.data) = _ :=
          ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by rw [hbase]; exact v1)
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v2]
      · intro hl
        have : (Sym.load rWin (16 * c) 8).eval (A.envAt k g st.data) = _ :=
          ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by rw [hbase]; exact v3 hl)
        rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The states' words fit**: the `36` output words' buffers of `8 · steps` bytes are apart. -/
theorem steps_fit {n : Nat} {pl : List (Option LeanVM.Protocol.Verifier.Placement)}
    (hs : splitStack (bufs0 n (stepsOf a)) pl = some (b, wins'))
    (hb : BufMem σ0 m0 a g ba b wins σ st.data) (h61 : stepsOf a < 2 ^ 61) : stepsOf a ≤ 2 ^ 58 := by
  obtain ⟨h1, h2⟩ := split_words hs
  by_cases hle : stepsOf a ≤ 2 ^ 58
  · exact hle
  exfalso
  obtain ⟨t, ht⟩ : ∃ t, stepsOf a = 2 ^ t := ⟨_, rfl⟩
  have h59 : 2 ^ 59 ≤ stepsOf a := by
    rw [ht] at hle ⊢
    exact Nat.pow_le_pow_right (by decide) (by
      rcases Nat.lt_or_ge t 59 with h | h
      · exact absurd (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ h)) hle
      · exact h)
  have hsub : ((List.range b.words.size).map fun w ↦ (ba.words w, 8 * (b.words.getD w #[]).size)).Sublist
      (blocksE g ba b) := by
    unfold blocksE BufAddrs.blocks
    exact (((((List.sublist_append_left _ _).cons _).cons _).cons _).cons _).cons _
  refine five_blocks (by rw [List.length_map, List.length_range, h1]; decide) (fun x hx ↦ ?_) (hb.apart.sublist hsub)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  have hw := List.mem_range.1 hw
  have hf := hb.fresh _ (hsub.subset hx) (by show 0 < 8 * _; rw [h2 w (by omega)]; omega)
  refine ⟨?_, hf.2.2.2.1⟩
  show 2 ^ 62 ≤ 8 * _
  rw [h2 w (by omega)]
  omega

end

end

end ProverAsm.Layout.X64.Build.S3
