module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Steps3
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `step_sums`' sums trampoline: `fold_group` on a block

`foldPre`: at a call of `fold_group::<N>`, its precondition and its confinement (`Conf`). `s115`: from a block's start to the calls' join, by the
instance for the group's count of slots.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift FoldGroupSpecR FoldGroupPre FoldGroupPost Conf OutAt FoldArgs FoldBitFoldAt DataFp ArgsFp ReadFp)
open ProverAsm.Statement.Commit (UsizeAt KsAt)

public section

variable [Kraken.Labels] {L : Lay} {x : Ctx}

omit [Kraken.Labels] in
/-- The block's facts across a leaf that keeps their ghosts. -/
theorem InB.step [Kraken.Labels] {t G b : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : InB x t G b g d) (hB : Base x g' d')
    (e : ∀ j, 44 ≤ j → j < 56 → g' j = g j) : InB x t G b g' d' :=
  { hB with t1 := h.t1, t2 := h.t2, g50 := (e 50 (by decide) (by decide)).trans h.g50, g51 := (e 51 (by decide) (by decide)).trans h.g51
            g52 := (e 52 (by decide) (by decide)).trans h.g52, hG := h.hG, g45 := (e 45 (by decide) (by decide)).trans h.g45
            g53 := (e 53 (by decide) (by decide)).trans h.g53, g54 := (e 54 (by decide) (by decide)).trans h.g54
            g55 := (e 55 (by decide) (by decide)).trans h.g55, hb := h.hb, g44 := (e 44 (by decide) (by decide)).trans h.g44
            g46 := (e 46 (by decide) (by decide)).trans h.g46, g47 := (e 47 (by decide) (by decide)).trans h.g47
            g48 := (e 48 (by decide) (by decide)).trans h.g48, g49 := (e 49 (by decide) (by decide)).trans h.g49 }

omit [Kraken.Labels] in
theorem usizeAt_congr {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hd : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' a n :=
  ⟨h.1, fun i hi ↦ (hd i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)).trans (h.2 i hi)⟩

/-- A group's fold, in the folds' blocks. -/
theorem JobEnv.foldB {y : Layout} {d : DataMem} (h : JobEnv y d) {G : Nat} (hG : G < y.gs.length) :
    ∀ b ∈ foldBl (y.row (y.grp G)) (y.tns.getD G (0, 0)), b ∈ y.foldBls := by
  intro b hb
  have hz : (y.grp G, y.tns.getD G (0, 0)) ∈ y.gs.zip y.tns := by
    have hT : G < y.tns.length := by rw [h.tns]; exact hG
    have hi : G < (y.gs.zip y.tns).length := by rw [List.length_zip]; omega
    have e : (y.gs.zip y.tns)[G] = (y.grp G, y.tns.getD G (0, 0)) := by
      rw [List.getElem_zip, Layout.grp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hT, List.getElem?_eq_getElem hG,
        Option.getD_some, Option.getD_some]
    exact e ▸ List.getElem_mem hi
  exact List.mem_flatMap.mpr ⟨_, hz, hb⟩

/-- **`fold_group`'s precondition at its call.** -/
theorem foldPre (h : Ok L x) {t G b N : Nat} {g : Nat → BitVec 64} {d1 : MachineData} (hI : InB x t G b g d1)
    (hf : Fixed x.m0 (fsz L) g) (hN : N ∈ FoldGroup.chunkCounts) (hlen : 8 * (x.y.grp G).2.length = N) (hsp : rspOf d1 = g 17)
    (hst : StackOk d1 x.Sf) (hmp : Mapped d1.dmem (g 17) (fsz L + 8)) (h1 : reg d1 .rdi = g 49) (h2 : reg d1 .rsi = g 33) (h3 : reg d1 .rdx = g 34)
    (h4 : reg d1 .rcx = g 32) (h8 : N ≠ 8 → reg d1 .r8 = g 46)
    (ha : FoldArgs N (x.y.grp G).2 (512 * t + 64 * b) (g 17 + BitVec.ofNat 64 (128 + L.d)) d1) :
    FoldGroupPre N x.Sf (x.y.row (x.y.grp G)).toList x.y.committed.toList x.y.n (x.y.grp G).2 (512 * t + 64 * b)
        (g 17 + BitVec.ofNat 64 (128 + L.d)) d1 ∧
      ∀ nib q, UsizeAt d1.dmem (ProverAsm.Statement.Commit.off (reg d1 .rdi) 32) nib.toNat →
        ReadFp N (reg d1 .rdi) nib (reg d1 .rsi) x.y.committed.toList.length d1 q → RdG x.y q ∨ InRange (g 17 + 8#64) 16 q := by
  have hB := hI.toBase
  have hE := h.env
  have hG := hI.hG
  obtain ⟨hgm, -, htab, hl4⟩ := h.grp_mem hG
  obtain ⟨sl1, sl2, sl3⟩ := h.slotB hG
  obtain ⟨ht, ht5, hn64, ht64⟩ := h.t_lt hI.toAtT
  have hfb := h.fb hf; have hroom := h.room; have hrsp := h.rsp
  have hb := hI.hb
  have e128 := (h.frameB hf (i := 128 + L.d) (by unfold fsz; omega)).2
  have rd : ∀ {q}, RdG x.y q → d1.dmem.get? q = x.m0.dmem.get? q := fun hq ↦ hB.read h hq
  have hN8 : N = 8 * (x.y.grp G).2.length := hlen.symm
  have hrow : (x.y.row (x.y.grp G)).size = 8 * N := by
    rw [Layout.row, ProverAsm.Model.KeccakGkr.size_groupRow, ← hlen]; omega
  have hnc : (x.y.row (x.y.grp G)).size / 8 = N := by rw [hrow, Nat.mul_div_cancel_left _ (by decide)]
  -- the group's fold
  obtain ⟨hfp, hfo⟩ := hE.folds
  obtain ⟨-, -, -, -, f32, f40, f48, -, fn⟩ := hfo G hG
  have hgd : x.y.gs.getD G (0, []) = x.y.grp G := rfl
  simp only [hgd, hnc] at f40 f48 fn
  have hbl := hE.foldB hG ((x.y.tns.getD G (0, 0)).2, 64 * (24 * N)) (by unfold foldBl; rw [hnc]; simp)
  have hnn : NoWrap (x.y.tns.getD G (0, 0)).2 (64 * (24 * N)) := hE.foldNw _ hbl
  have hNp : N ≤ 64 := by rcases hl4 with e | e | e | e <;> omega
  have fR : ∀ i < 56, InRange x.y.fp (56 * x.y.gs.length) (x.y.fp + BitVec.ofNat 64 (56 * G) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_ofNat (by omega) (by omega)
  have fRG : ∀ {q}, InRange x.y.fp (56 * x.y.gs.length) q → RdG x.y q := fun hq ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))))
  have bR : ∀ {q}, InRange (x.y.tns.getD G (0, 0)).2 (64 * (24 * N)) q → ∃ b ∈ x.y.foldBls, InRange b.1 b.2 q := fun hq ↦ ⟨_, hbl, hq⟩
  have bRG : ∀ {q}, (∃ b ∈ x.y.foldBls, InRange b.1 b.2 q) → RdG x.y q := fun hq ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))))
  have cRG : ∀ {q}, InRange x.y.cp (8 * x.y.committed.size) q → RdG x.y q := fun hq ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))))))
  have mRG : ∀ {q}, (∃ N ∈ FoldGroup.chunkCounts, q = addrOf (FoldGroup.maskLabel N)) → RdG x.y q := fun hq ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))))))
  have fE : ∀ o v, o + 8 ≤ 56 → UsizeAt x.m0.dmem (ProverAsm.Statement.Commit.off (x.y.fp + BitVec.ofNat 64 (56 * G)) o) v →
      UsizeAt d1.dmem (ProverAsm.Statement.Commit.off (reg d1 .rdi) o) v := fun o v ho hv ↦ by
    rw [h1, hI.g49]
    refine usizeAt_congr hv fun i hi ↦ rd (fRG ?_)
    rw [ProverAsm.Statement.Commit.off, BitVec.add_assoc (x.y.fp + _), ← BitVec.ofNat_add]
    exact fR _ (by omega)
  have hbf : FoldBitFoldAt d1.dmem N (reg d1 .rdi) (x.y.tns.getD G (0, 0)).2 (x.y.row (x.y.grp G)).toList := by
    refine ⟨fE 32 _ (by decide) f32, fE 40 _ (by decide) f40, fE 48 _ (by decide) f48, ?_, hnn, fun e he hh hh2 i hi ↦ ?_⟩
    · rw [h1, hI.g49]
      unfold NoWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [Array.toArray_toList, ← fn e he hh hh2 i hi]
      refine rd (bRG (bR ?_))
      exact inRange_ofNat (by omega) (by unfold NoWrap at hnn; omega)
  have hnib : ∀ nib : BitVec 64, UsizeAt d1.dmem (ProverAsm.Statement.Commit.off (reg d1 .rdi) 32) nib.toNat → nib = (x.y.tns.getD G (0, 0)).2 :=
    fun nib hu ↦ BitVec.eq_of_toNat_eq (LibcWitness.WordAt.eq (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hu)
      (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hbf.1))
  -- the data are bytes that the job reads
  have hdata : ∀ q, DataFp N (reg d1 .rdi) (x.y.tns.getD G (0, 0)).2 (reg d1 .rsi) x.y.committed.toList.length q →
      (InRange x.y.fp (56 * x.y.gs.length) q ∨ (∃ b ∈ x.y.foldBls, InRange b.1 b.2 q) ∨ InRange x.y.cp (8 * x.y.committed.size) q ∨
        (∃ N ∈ FoldGroup.chunkCounts, q = addrOf (FoldGroup.maskLabel N)) ∨ InRange (gotAddr "memset") 8 q) := by
    intro q hq
    rcases hq with hq | hq | hq | hq | hq
    · rw [h1, hI.g49] at hq
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      rw [ProverAsm.Statement.Commit.off, BitVec.add_assoc (x.y.fp + _), ← BitVec.ofNat_add]
      exact .inl (fR _ (by omega))
    · exact .inr (.inl (bR hq))
    · rw [h2, hB.g33, Array.length_toList] at hq; exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl ⟨N, hN, hq⟩)))
    · exact .inr (.inr (.inr (.inr hq)))
  have hdataR : ∀ q, DataFp N (reg d1 .rdi) (x.y.tns.getD G (0, 0)).2 (reg d1 .rsi) x.y.committed.toList.length q → RdG x.y q := fun q hq ↦ by
    rcases hdata q hq with hq | hq | hq | hq | hq
    exacts [fRG hq, bRG hq, cRG hq, mRG hq, .inr hq]
  have hargs : ∀ q, ArgsFp N d1 q → InRange (g 17 + 8#64) 16 q ∨ InRange (x.y.sps.getD G 0) (8 * (x.y.grp G).2.length) q := by
    rintro q (hq | ⟨hN', hq⟩)
    · rw [hsp] at hq; exact .inl hq
    · rw [h8 hN', hI.g46, show N / 8 = (x.y.grp G).2.length by omega] at hq
      exact .inr hq
  have hsR : ∀ {q}, InRange (x.y.sps.getD G 0) (8 * (x.y.grp G).2.length) q → RdG x.y q := fun {q} hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact sl2 _ hj
  have hstk : ∀ q, InRange (g 17 + 8#64) 16 q → (g 17).toNat + 8 ≤ q.toNat ∧ q.toNat < (g 17).toNat + 24 := fun q hq ↦ by
    have e8 := (h.frameB hf (i := 8) (by unfold fsz; omega)).2
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; unfold fsz at hfb; omega), e8] at hq
    omega
  have hout : ∀ q, InRange (g 17 + BitVec.ofNat 64 (128 + L.d)) FoldGroup.outBytes q → (g 17).toNat + (128 + L.d) ≤ q.toNat ∧
      q.toNat < (g 17).toNat + (1664 + L.d) := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e128]; unfold fsz at hfb; simp only [FoldGroup.outBytes]; omega), e128] at hq
    simp only [FoldGroup.outBytes] at hq
    omega
  have hcs : ∀ q, (g 17).toNat - x.Sf ≤ q.toNat → q.toNat < (g 17).toNat + fsz L + 8 → ¬ RdG x.y q := fun q q1 q2 ↦
    (h.off q ((h.scrR q).2 (by omega))).1
  refine ⟨⟨(x.y.tns.getD G (0, 0)).2, hst, h.rule hf hsp hB.df, ?_, hbf, ?_, ?_, ?_, ha, ?_, ?_, ?_, h.gotN, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Array.length_toList]; exact hrow
  · -- `committed`
    have hk := ksAt_of_slice hE.committed
    rw [h2, hB.g33]
    refine ⟨hk.1, fun i hi ↦ (rd (cRG ?_)).trans (hk.2 i hi)⟩
    have hl := ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes x.y.committed.toList
    rw [hl, Array.length_toList] at hi
    have := hk.1
    unfold NoWrap at this; rw [Array.length_toList] at this
    exact inRange_ofNat hi (by omega)
  · rw [h3, hB.g34, toNat_ofNat_of (LibcWitness.WordAt.lt64 hE.f.2.2.2.1), Array.length_toList]
  · rw [h4, hB.g32, toNat_ofNat_of hn64]
  · intro s hs
    have := hE.slots _ hgm s hs
    have h64 := LibcWitness.WordAt.lt64 hE.f.2.2.2.1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · have hm := (hE.masks N hN).1
    rw [rd (mRG ⟨N, hN, rfl⟩)]
    have := hm.byte (i := 0) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact h.got.of_agree fun i hi ↦ rd (.inr (inRange_ofNat hi (by decide)))
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmp _ (by simp only [FoldGroup.outBytes] at hi; unfold fsz; omega)
  · unfold NoWrap; rw [e128]; unfold fsz at hfb; simp only [FoldGroup.outBytes]; omega
  · rw [hsp]; unfold Apart; rw [e128]; omega
  · intro q hq
    have hsr : ∀ q, scratchRet d1 x.Sf q → (g 17).toNat - x.Sf ≤ q.toNat ∧ q.toNat < (g 17).toNat + 8 := fun q hq ↦ by
      rwa [KeccakGkr.scratchRet_iff hst.1 hst.2.1, hsp] at hq
    have hR : RdG x.y q → ¬ scratchRet d1 x.Sf q ∧ ¬ InRange (g 17 + BitVec.ofNat 64 (128 + L.d)) FoldGroup.outBytes q := fun hR ↦
      ⟨fun hs ↦ hcs q (hsr q hs).1 (by have := (hsr q hs).2; omega) hR, fun ho ↦ hcs q (by have := hout q ho; omega)
        (by have := hout q ho; unfold fsz; omega) hR⟩
    rcases hq with hq | hq
    · exact hR (hdataR q hq)
    · rcases hargs q hq with hq | hq
      · have := hstk q hq
        exact ⟨fun hs ↦ by have := hsr q hs; omega, fun ho ↦ by have := hout q ho; omega⟩
      · exact hR (hsR hq)
  · intro q hq hd
    rcases hargs q hq with hq | hq
    · have := hstk q hq
      exact hcs q (by omega) (by unfold fsz; omega) (hdataR q hd)
    · exact hE.slAp G hG q hq (hdata q hd)
  · intro q hq hs
    rw [KeccakGkr.scratch_iff hst.1, hsp] at hs
    have := hout q hq
    omega
  · intro nib q hu hq
    rw [hnib nib hu] at hq
    rcases hq with hq | hq
    · exact .inl (hdataR q hq)
    · exact (hargs q hq).elim .inr fun hq ↦ .inl (hsR hq)

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **`fold_group::<N>` on a block**, from its call to its return: it does not stop, as the group's slots are columns of `committed`
(`JobEnv.slots`). -/
theorem foldE (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t G b N : Nat} (hN : N ∈ FoldGroup.chunkCounts) (hF : FoldGroupSpecR tr x.Rd x.Wr N x.Sf)
    {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 (fsz L) (x.Out L) noH A (PC x N t G b) g st)
    {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex)
    (hex : ∀ r j n, 11 ≤ r → ex[r - 11]? = some (j, n) → ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call (FoldGroup.label N) i))
    (hok : CallOk L [] A (cRet L i) S)
    (h1 : reg st1.data .rdi = g 49 ∧ reg st1.data .rsi = g 33 ∧ reg st1.data .rdx = g 34 ∧ reg st1.data .rcx = g 32)
    (h8 : N ≠ 8 → reg st1.data .r8 = g 46)
    (ha : Base x g st1.data → rspOf st1.data = g 17 → (rspOf st1.data).toNat + 24 ≤ 2 ^ 64 →
      FoldArgs N (x.y.grp G).2 (512 * t + 64 * b) (g 17 + BitVec.ofNat 64 (128 + L.d)) st1.data) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (cRet L i) (PR L x t G b) g' st') st1 := by
  obtain ⟨⟨hI, g56, g57, hbuf⟩, g59, hlen⟩ := hA.p
  have hB := hI.toBase
  have hf := hA.fixed
  obtain ⟨hr1, hst1, hmp, htop, hin⟩ := callStk h hA hrs hm hok.2.2
  have hlim : writesWithin S (limF L) = true := by
    have := hok.1
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  obtain ⟨hB1, -⟩ := leafF h (g' := g) hA hB hrs hm (frame_le L).1 hlim fun _ _ _ ↦ rfl
  have hI1 : InB x t G b g st1.data := hI.step hB1 fun _ _ _ ↦ rfl
  obtain ⟨hpre, hread⟩ := foldPre h hI1 hf hN hlen hr1 hst1 hmp h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h8
    (ha hB1 hr1 (by rw [hr1]; unfold fsz at htop; omega))
  have e128 := (h.frameB hf (i := 128 + L.d) (by unfold fsz; omega)).2
  have hcf : Conf tr x.Rd x.Wr N x.Sf x.y.committed.toList.length (g 17 + BitVec.ofNat 64 (128 + L.d)) st1.data := by
    refine ⟨hl, fun nib q hu hq ↦ ?_, fun q q1 q2 ↦ ?_, fun q hq ↦ ?_⟩
    · rcases hread nib q hu hq with hq | hq
      · exact .inl hq
      · have e8 := (h.frameB hf (i := 8) (by unfold fsz; omega)).2
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; unfold fsz at htop; omega), e8] at hq
        exact .inr (.inr (hin q (by omega) (by unfold fsz; omega)))
    · rw [hr1] at q1 q2
      have := hin q q1 (by unfold fsz; omega)
      exact ⟨.inr (.inr this), .inr this⟩
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e128]; unfold fsz at htop; simp only [FoldGroup.outBytes]; omega), e128] at hq
      simp only [FoldGroup.outBytes] at hq
      have := hin q (by omega) (by unfold fsz; omega)
      exact ⟨.inr (.inr this), .inr this⟩
  obtain ⟨m1, pc1⟩ := st1
  obtain ⟨hpc1, hret⟩ := hpc
  simp only at hpc1
  subst hpc1
  refine Eventually.bindR (hF _ _ _ _ _ _ m1 hcf hpre) fun st2 hst2 ↦ ?_
  rcases hst2 with ⟨hpc2, hsp2, hpo⟩ | hstop
  · refine .done _ ⟨_, callRes (B := cRet L i) (P' := PR L x t G b) h hA hB hrs hex hm (Qc := FoldGroupPost N x.Sf
      (x.y.row (x.y.grp G)).toList x.y.committed.toList x.y.n (x.y.grp G).2 (512 * t + 64 * b) (g 17 + BitVec.ofNat 64 (128 + L.d)))
      (fun m2 hq ↦ ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩) rfl hok rfl rfl rfl (fun _ _ _ ↦ rfl) (fun st3 hq hB3 hb3 ↦ ?_) (hpc2.trans hret) hsp2 hpo⟩
    refine ⟨⟨hI.step hB3 fun _ _ _ ↦ rfl, g56, g57, buffer_congr hb3 hbuf⟩, ?_⟩
    have ho := hq.1
    have eN : ProverAsm.Model.KeccakGkr.groupChunks (x.y.grp G).2.length = N := by
      rcases (h.grp_mem hI.hG).2.2.2 with e | e | e | e <;> rw [← hlen, e] <;> rfl
    intro q hq'
    have := ho q hq'
    rw [Layout.foldV, eN]
    exact this
  · -- the block's words are in the slot's column
    obtain ⟨-, s, hs, hlt⟩ := hstop
    have hsl := h.env.slots _ (h.grp_mem hI.hG).1 s hs
    have ht := (h.t_lt hI.toAtT).2.1
    have hb8 := hI.hb
    rw [Array.length_toList] at hlt
    rw [Nat.succ_mul] at hsl
    omega

/-- A word of a leaf's frame. -/
theorem args_word {A : Cut2} {S : SState} {rs : List (Reg64 × Sym)} {ws : List Write} (h : argsOk A S rs ws = true)
    {g : Nat → BitVec 64} {d d1 : MachineData} (hm : Match (A.envAt k g d) S d1) {o : Nat} {v : Sym}
    (hw : ⟨0, o, 8, v⟩ ∈ ws) : WordAt d1.dmem ((A.envAt k g d).base 0 + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g d)).toNat := by
  unfold argsOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (g' := g) (d' := d) (ret' := (Host.addrOf (k + A.ret)).toBitVec) (fun _ _ ↦ rfl) hm (List.all_eq_true.mp h.2 _ hw)
  refine wordAt_of_digits (by have := (v.eval (A.envAt k g d)).isLt; simpa using this) fun i hi ↦ ?_
  have := hby i hi
  simp only at this
  have hb' : (A.envAt k g d).base 0 = b := hb
  rw [hb', BitVec.add_assoc, ← BitVec.ofNat_add, this, Sym.byteOf, Nat.pow_mul]
  rfl

variable {code : List Directive} (C : TrampCode L code)

/-- The confinement of a cut with the region `11` the one slot. -/
theorem in144 (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) (hB : Base x g d)
    (hR : ∀ i < 8, RdG x.y (g 46 + BitVec.ofNat 64 i)) :
    (c144 L).In x.Rd x.Wr g ∧ ∀ r j n, 11 ≤ r → [(46, 8)][r - 11]? = some (j, n) → ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i) := by
  have hex : ∀ r j n, 11 ≤ r → [(46, 8)][r - 11]? = some (j, n) → r = 11 ∧ ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i) := fun r j n h11 hj ↦ by
    have hr : r = 11 := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    subst hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
    exact ⟨rfl, hR⟩
  refine ⟨h.cutIn (ex := [(46, 8)]) hf hB rfl (fun r h0 h1 ↦ by
    show r ∈ roB ++ [11]
    interval_cases r <;> decide) fun r j n h11 hj i hi ↦ ?_, fun r j n h11 hj ↦ (hex r j n h11 hj).2⟩
  obtain ⟨rfl, h2⟩ := hex r j n h11 hj
  exact ⟨.inl (h2 i hi), fun hn ↦ absurd (show 11 ∈ roB ++ [11] by decide) hn⟩

include C

/-- **A block's fold**: from its start to the calls' join. -/
theorem s115 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) (hF : ∀ N ∈ FoldGroup.chunkCounts, FoldGroupSpecR tr x.Rd x.Wr N x.Sf)
    {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c115 L) (P115 x t G b) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c164 L) (PR L x t G b) g' st') st := by
  obtain ⟨hI, g56, g57, hbuf⟩ := hA.p
  have hB := hI.toBase
  obtain ⟨sl1, sl2, sl3⟩ := h.slotB hI.hG
  have hl4 := (h.grp_mem hI.hG).2.2.2
  have hcnt : ∀ {n : Nat} {v : Bool}, n < 2 ^ 64 → (SBool.cmp .eq .W64 (.var 47) (.lit n)).eval ((c115 L).envAt k g st.data) = v →
      v = decide ((x.y.grp G).2.length = n) := fun {n v} hn hv ↦ by
    rw [← hv, ev_eq]
    show decide (g 47 = BitVec.ofNat 64 n) = _
    rw [hI.g47]
    exact decide_eq_decide.mpr ⟨fun e ↦ ofNat_inj (by omega) hn e, fun e ↦ by rw [e]⟩
  -- the call cut's facts after a leaf of the block's start
  have g59 : gOf σCall ((c115 L).envAt k g st.data) 59 = BitVec.ofNat 64 (512 * t + 64 * b) := by
    show BinOp.apply .add .W64 (g 55) (BinOp.apply .shl .W64 (g 56) (BitVec.ofNat 64 6)) = _
    rw [hI.g55, g56, shl_val _ (by decide), BitVec.ofNat_add, Nat.mul_comm b]
    simp [BinOp.apply, low_W64, ext_W64]
  have hPC : ∀ {S : SState} {st1 : MachineState}, Match ((c115 L).envAt k g st.data) S st1.data → writesWithin S (limF L) = true →
      8 * (x.y.grp G).2.length = 8 * (x.y.grp G).2.length → PC x (8 * (x.y.grp G).2.length) t G b (gOf σCall ((c115 L).envAt k g st.data)) st1.data := by
    intro S st1 hm hw _
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf σCall ((c115 L).envAt k g st.data)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).1 hw
      fun j h1 h2 ↦ by interval_cases j <;> rfl
    exact ⟨⟨hI.step hB' fun j h1 h2 ↦ by interval_cases j <;> rfl, g56, g57, buffer_congr hb hbuf⟩, g59, rfl⟩
  -- from a call's return to the join
  have join : ∀ {i : Nat} {S : SState} {g1 : Nat → BitVec 64} {st1 : MachineState},
      run code C.jt (cuts L) (cRet L i).i (cRet L i).S = some [⟨[], S, .at L.r64⟩] → EdgeOk [] (cRet L i) (c164 L) S (limF L) (limF L) →
      writesWithin S [] = true → At2 k x.m0 (fsz L) (x.Out L) noH (cRet L i) (PR L x t G b) g1 st1 →
      Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c164 L) (PR L x t G b) g' st') st1 := by
    intro i S g1 st1 hw hok hq h1
    obtain ⟨⟨hI1, h56, h57, hb1⟩, ho⟩ := h1.p
    refine At2.walkR hl hp h1 (h.cutIn0 h1.fixed hI1.toBase rfl rfl) hw ⟨trivial, trivial⟩ ⟨?_, trivial⟩
    rintro st2 ⟨hm, -, hpc⟩
    have hs : ∀ q, st2.data.dmem.get? q = st1.data.dmem.get? q := fun q ↦ hm.sameOutside_within h1.wf hq q fun ⟨_, h, _⟩ ↦ by cases h
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf [] ((cRet L i).envAt k g1 st1.data)) h1 hI1.toBase (ex := []) (List.append_nil _).symm hm (frame_le L).1
      (edge_lim hok.1) fun _ _ _ ↦ rfl
    exact .done _ ⟨_, edge (B := c164 L) h1 hm hpc hok (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨⟨hI1.step hB' fun _ _ _ ↦ rfl, h56, h57, buffer_congr hb hb1⟩, fun q hq i hi ↦ (hs _).trans (ho q hq i hi)⟩⟩
  -- the arguments that a call has in the frame and in registers
  have regs : ∀ {A : Cut2} {S : SState} {rs : List (Reg64 × Sym)} {ws : List Write} {g1 : Nat → BitVec 64} {d d1 : MachineData},
      argsOk A S (foldArgs ++ rs) ws = true → Match (A.envAt k g1 d) S d1 →
      reg d1 .rdi = g1 49 ∧ reg d1 .rsi = g1 33 ∧ reg d1 .rdx = g1 34 ∧ reg d1 .rcx = g1 32 := fun ha hm ↦
    ⟨args_reg ha hm (v := .var 49) (by simp [foldArgs]), args_reg ha hm (v := .var 33) (by simp [foldArgs]),
      args_reg ha hm (v := .var 34) (by simp [foldArgs]), args_reg ha hm (v := .var 32) (by simp [foldArgs])⟩
  have slotsAt : ∀ {g1 : Nat → BitVec 64} {d1 : MachineData}, Base x g1 d1 → g1 46 = x.y.sps.getD G 0 → ∀ a, a = g1 46 →
      NoWrap a (8 * (x.y.grp G).2.length) ∧ ∀ i < (x.y.grp G).2.length, UsizeAt d1.dmem (ProverAsm.Statement.Commit.off a (8 * i)) ((x.y.grp G).2.getD i 0) := by
    rintro g1 d1 hB1 h46 a rfl
    rw [h46]
    refine ⟨sl1, fun i hi ↦ ?_⟩
    have e : (x.y.grp G).2.getD i 0 = (x.y.grp G).2[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [e]
    refine usizeAt_congr (sl3 i hi) fun j hj ↦ hB1.read h ?_
    rw [ProverAsm.Statement.Commit.off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sl2 _ (by omega)
  have t9 : ∀ {g1 : Nat → BitVec 64}, g1 59 = BitVec.ofNat 64 (512 * t + 64 * b) → (g1 59).toNat = 512 * t + 64 * b := fun e ↦ by
    obtain ⟨-, h1, h2, -⟩ := h.t_lt hI.toAtT; have := hI.hb
    rw [e, toNat_ofNat_of (by omega)]
  have hout : ∀ {A : Cut2} {ex : List (Nat × Nat)} {g1 : Nat → BitVec 64} {d : MachineData}, A.rs = rsB L ++ ex →
      (Sym.ptr 0 (128 + L.d : Nat)).eval (A.envAt k g1 d) = g1 17 + BitVec.ofNat 64 (128 + L.d) ∧ (A.envAt k g1 d).base 0 = g1 17 := fun {A ex g1 d} hrs ↦ by
    have e : (A.envAt k g1 d).base 0 = g1 17 :=
      Env.base_eq (env := A.envAt k g1 d) (show (A.regions g1)[0]? = some (g1 17, fsz L + 8) by rw [Cut.regions_get, hrs]; rfl)
    refine ⟨?_, e⟩
    show (A.envAt k g1 d).base 0 + BitVec.ofInt 64 ((128 + L.d : Nat) : Int) = _
    rw [e, BitVec.ofInt_natCast]
  have he2 : ∀ a : BitVec 64, a + BitVec.ofNat 64 8 = a + 8#64 ∧ a + BitVec.ofNat 64 16 = a + 16#64 := fun _ ↦ ⟨rfl, rfl⟩
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.w115 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- one slot
    rintro st1 ⟨hm, hc, hpc⟩
    have hn : (x.y.grp G).2.length = 1 := of_decide_eq_true (hcnt (by decide) hc.1).symm
    have hP := hPC hm (edge_lim C.ok_w115_8.1) rfl
    rw [hn] at hP
    have h46 := hP.1.1.g46
    have hR8 : ∀ i < 8, RdG x.y (gOf σCall ((c115 L).envAt k g st.data) 46 + BitVec.ofNat 64 i) := fun i hi ↦ by rw [h46]; exact sl2 i (by omega)
    have h1 := edge (B := c144 L) (P' := PC x 8 t G b) hA hm hpc C.ok_w115_8 (fun _ h ↦ .inl h)
      (h.freshRo (j := 46) (n := 8) (hA.fixed.of_low fun j hj ↦ by interval_cases j <;> rfl) hP.1.1.toBase rfl rfl rfl (by decide)
        (by rw [h46]; unfold NoWrap; omega) hR8)
      (by intro q hq; rw [List.mem_singleton.mp hq]; exact (BitVec.add_zero _).symm) rfl hP
    obtain ⟨hin, hex⟩ := in144 h h1.fixed hP.1.1.toBase hR8
    refine At2.walkR hl hp h1 hin C.w144 ⟨rfl, trivial⟩ ⟨?_, trivial⟩
    rintro st2 ⟨hm2, -, hpc2⟩
    refine Eventually.bindR (foldE h hl (by decide) (hF 8 (by decide)) h1 (ex := [(46, 8)]) rfl hex hm2 hpc2 C.ok_w144 (regs C.a144 hm2) (fun h ↦ absurd rfl h)
      fun hB2 hr ht ↦ ⟨by rw [hn], ht, ?_, ?_, ?_⟩) fun st3 h3 ↦ ?_
    · rw [show reg st2.data .r8 = _ from args_reg C.a144 hm2 (r := .r8) (v := .load 11 0 8) (by simp [foldArgs])]
      have hu := (slotsAt hP.1.1.toBase h46 _ rfl).2 0 (by omega)
      have e : (Sym.load 11 0 8).eval ((c144 L).envAt k (gOf σCall ((c115 L).envAt k g st.data)) st1.data) = BitVec.ofNat 64 ((x.y.grp G).2.getD 0 0) :=
        LibcWitness.load_of_wordAt (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hu)
      rw [e, toNat_ofNat_of hu.1]
    · rw [show reg st2.data .r9 = _ from args_reg C.a144 hm2 (r := .r9) (v := .var 59) (by simp [foldArgs])]
      exact t9 g59
    · have := args_word C.a144 hm2 (o := 8) (v := .ptr 0 (128 + L.d : Nat)) (by simp)
      rw [(hout (A := c144 L) (ex := [(46, 8)]) rfl).1, (hout (A := c144 L) (ex := [(46, 8)]) rfl).2, ← hr] at this
      exact hr ▸ this
    · exact h3.elim fun g3 h4 ↦ join C.w153 C.ok_w153 C.q153 h4
  · -- two slots
    rintro st1 ⟨hm, hc, hpc⟩
    have hn : (x.y.grp G).2.length = 2 := of_decide_eq_true (hcnt (by decide) hc.1).symm
    have hP := hPC hm (edge_lim C.ok_w115_16.1) rfl
    rw [hn] at hP
    have h46 := hP.1.1.g46
    have h1 := edge (B := c135 L) (P' := PC x 16 t G b) hA hm hpc C.ok_w115_16 (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl hP
    refine At2.walkR hl hp h1 (h.cutIn0 h1.fixed hP.1.1.toBase rfl rfl) C.w135 ⟨rfl, trivial⟩ ⟨?_, trivial⟩
    rintro st2 ⟨hm2, -, hpc2⟩
    have hr8 : reg st2.data .r8 = _ := args_reg C.a135 hm2 (r := .r8) (v := .var 46) (by simp [foldArgs])
    refine Eventually.bindR (foldE h hl (by decide) (hF 16 (by decide)) h1 (ex := []) (List.append_nil _).symm (fun r j n _ hn ↦ by simp at hn) hm2 hpc2
      C.ok_w135 (regs C.a135 hm2) (fun _ ↦ hr8) fun hB2 hr ht ↦ ⟨by rw [hn], ht, (slotsAt hB2 h46 _ hr8).1, (slotsAt hB2 h46 _ hr8).2, ?_, ?_⟩) fun st3 h3 ↦ ?_
    · rw [show reg st2.data .r9 = _ from args_reg C.a135 hm2 (r := .r9) (v := .var 59) (by simp [foldArgs])]
      exact t9 g59
    · have := args_word C.a135 hm2 (o := 8) (v := .ptr 0 (128 + L.d : Nat)) (by simp)
      rw [(hout (A := c135 L) (ex := []) (List.append_nil _).symm).1, (hout (A := c135 L) (ex := []) (List.append_nil _).symm).2, ← hr] at this
      exact hr ▸ this
    · exact h3.elim fun g3 h4 ↦ join C.w142 C.ok_w142 C.q142 h4
  · -- eight slots
    rintro st1 ⟨hm, hc, hpc⟩
    have h1' : (x.y.grp G).2.length ≠ 1 := of_decide_eq_false (hcnt (by decide) hc.2.2.1).symm
    have h2' : (x.y.grp G).2.length ≠ 2 := of_decide_eq_false (hcnt (by decide) hc.2.1).symm
    have h4' : (x.y.grp G).2.length ≠ 4 := of_decide_eq_false (hcnt (v := false) (by decide) (by
      have : (!SBool.eval _ _) = true := hc.1
      simpa using this)).symm
    have hn : (x.y.grp G).2.length = 8 := by omega
    have hP := hPC hm (edge_lim C.ok_w115_64.1) rfl
    rw [hn] at hP
    have h46 := hP.1.1.g46
    have h1 := edge (B := c155 L) (P' := PC x 64 t G b) hA hm hpc C.ok_w115_64 (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl hP
    refine At2.walkR hl hp h1 (h.cutIn0 h1.fixed hP.1.1.toBase rfl rfl) C.w155 ⟨rfl, trivial⟩ ⟨?_, trivial⟩
    rintro st2 ⟨hm2, -, hpc2⟩
    have hr8 : reg st2.data .r8 = _ := args_reg C.a155 hm2 (r := .r8) (v := .var 46) (by simp [foldArgs])
    refine foldE h hl (by decide) (hF 64 (by decide)) h1 (ex := []) (List.append_nil _).symm (fun r j n _ hn ↦ by simp at hn) hm2 hpc2
      C.ok_w155 (regs C.a155 hm2) (fun _ ↦ hr8) fun hB2 hr ht ↦ ⟨by rw [hn], ht, ?_, (slotsAt hB2 h46 _ hr8).1, (slotsAt hB2 h46 _ hr8).2, ?_, ?_⟩
    · rw [show reg st2.data .r9 = _ from args_reg C.a155 hm2 (r := .r9) (v := .var 47) (by simp [foldArgs])]
      show (gOf σCall ((c115 L).envAt k g st.data) 47).toNat = _
      rw [hP.1.1.g47, toNat_ofNat_of (by omega)]
    · have := args_word C.a155 hm2 (o := 8) (v := .var 59) (by simp)
      rw [(hout (A := c155 L) (ex := []) (List.append_nil _).symm).2, ← hr] at this
      rw [← t9 g59]
      exact this
    · have := args_word C.a155 hm2 (o := 16) (v := .ptr 0 (128 + L.d : Nat)) (by simp)
      rw [(hout (A := c155 L) (ex := []) (List.append_nil _).symm).1, (hout (A := c155 L) (ex := []) (List.append_nil _).symm).2, ← hr] at this
      exact hr ▸ this
  · -- four slots
    rintro st1 ⟨hm, hc, hpc⟩
    have hn : (x.y.grp G).2.length = 4 := of_decide_eq_true (hcnt (v := true) (by decide) (by
      have : (!SBool.eval _ _) = false := hc.1
      simpa using this)).symm
    have hP := hPC hm (edge_lim C.ok_w115_32.1) rfl
    rw [hn] at hP
    have h46 := hP.1.1.g46
    have h1 := edge (B := c127 L) (P' := PC x 32 t G b) hA hm hpc C.ok_w115_32 (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl hP
    refine At2.walkR hl hp h1 (h.cutIn0 h1.fixed hP.1.1.toBase rfl rfl) C.w127 ⟨rfl, trivial⟩ ⟨?_, trivial⟩
    rintro st2 ⟨hm2, -, hpc2⟩
    have hr8 : reg st2.data .r8 = _ := args_reg C.a127 hm2 (r := .r8) (v := .var 46) (by simp [foldArgs])
    refine Eventually.bindR (foldE h hl (by decide) (hF 32 (by decide)) h1 (ex := []) (List.append_nil _).symm (fun r j n _ hn ↦ by simp at hn) hm2 hpc2
      C.ok_w127 (regs C.a127 hm2) (fun _ ↦ hr8) fun hB2 hr ht ↦ ⟨by rw [hn], ht, (slotsAt hB2 h46 _ hr8).1, (slotsAt hB2 h46 _ hr8).2, ?_, ?_⟩) fun st3 h3 ↦ ?_
    · rw [show reg st2.data .r9 = _ from args_reg C.a127 hm2 (r := .r9) (v := .var 59) (by simp [foldArgs])]
      exact t9 g59
    · have := args_word C.a127 hm2 (o := 8) (v := .ptr 0 (128 + L.d : Nat)) (by simp)
      rw [(hout (A := c127 L) (ex := []) (List.append_nil _).symm).1, (hout (A := c127 L) (ex := []) (List.append_nil _).symm).2, ← hr] at this
      exact hr ▸ this
    · exact h3.elim fun g3 h4 ↦ join C.w133 C.ok_w133 C.q133 h4

end

end ProverX64V3Clmul.KeccakGkr.StepSums
