module

public import ProverAsm.Bus.X64.Balance.Decompose.Leave
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# From the function's cuts into the sides' loop

`Body.loopFacts`: at a cut of the function whose held blocks are the `ProverState`'s, the loop's own (`W g`, `C g`, `L`) and those of the parts before (`liveB`), the facts of a cut of the loop (`PSideG`) hold over this cut as an
entry, all held blocks but the `ProverState`'s counted as the runtime's (`countRt`). What the memory holds is given: `StaticAt` is the data of the parts before.

`LoopFrom`: what the loop's origin (`Origin`) says of the function's call and of the loop's head.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64 ProverAsm.Model.Bus.Balance
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (InBlk Blocks Below inBlk_of blk_byte InputsKept SideOk)
open ProverAsm.Bus.X64.Balance.Decompose
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus

@[expose] public section

/-- **The origin is the head of the loop of this call**: the transcript at the function's entry; the seven blocks of the parts before are seven blocks; each side's weights are `w` or the count side's. -/
structure LoopFrom (c : Call) (o : Origin) : Prop where
  sponge : o.sponge = c.a.ps.sponge
  proof : o.proof = c.a.ps.proof
  inj : ∀ i ∈ liveGhosts, ∀ j ∈ liveGhosts, o.ghosts i = o.ghosts j → i = j
  sideW : ∀ l < 3, o.ghosts (59 + 7 * l) = o.ghosts (if l = 2 then 33 else 37)

/-- **The data of the parts before, in memory**: `DecStatic` without the blocks that hold it. -/
def StaticAt (a : BalanceArgs) (m0 : MachineData) (w : List E) (beta : E) (zeta : List E) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  (EsAt d (g 55) zeta ∧ (g 56).toNat = zeta.length ∧ zeta.length ≤ (g 54).toNat ∧ zeta.length = (layout (push a)).mu) ∧ (EsAt d (g 37) w ∧ w.length = 2 ^ busBits) ∧
  (∀ l < 3, g (57 + 7 * l) = (sideBlocks m0 l).1 ∧ (g (58 + 7 * l)).toNat = (sideBlocks m0 l).2 ∧ EsAt d (g (59 + 7 * l)) (Decompose.sideW w l) ∧ (g (60 + 7 * l)).toNat = (Decompose.sideW w l).length ∧
    (sideBeta beta l).toBytes = wordsBytes [g (61 + 7 * l), g (62 + 7 * l), g (63 + 7 * l)] ∧ WordsAt d (g (43 + 4 * l)) ((lays a).getD l ⟨0, []⟩).offsets ∧
    (g (44 + 4 * l)).toNat = ((lays a).getD l ⟨0, []⟩).offsets.length ∧ (g (45 + 4 * l)).toNat = ((lays a).getD l ⟨0, []⟩).mu) ∧
  (g 40).toNat = 2 ^ busBits ∧ NoWrap (g 38) (16 * 2 ^ busBits) ∧ ∀ s < 2 ^ busBits, UsizeAt d (off (g 38) (16 * s)) (pubAddr a m0 s) ∧ UsizeAt d (off (g 38) (16 * s + 8)) (pubLen a)

end

public section

section
variable {a : BalanceArgs} {σ0 σ : RtState} {m0 m0' : MachineData} {w zeta : List E} {beta : E} {g : Nat → BitVec 64} {md md' : MachineData}

theorem _root_.ProverAsm.Bus.X64.Balance.Decompose.DecStatic.at (h : DecStatic a σ0 m0 w beta zeta σ g md) : StaticAt a m0 w beta zeta g md.dmem := by
  obtain ⟨hz, -, hz1, hz2, hz3, hw, -, hw1, hs, hp1, hp2, -, hp⟩ := h
  refine ⟨⟨hz, hz1, hz2, hz3⟩, ⟨hw, hw1⟩, fun l hl ↦ ?_, hp1, hp2, hp⟩
  obtain ⟨h1, h2, h3, -, h4, h5, h6, -, h7, h8⟩ := hs l hl
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem StaticAt.dec (h : StaticAt a m0 w beta zeta g md.dmem) (hH : ∀ x ∈ staticRegs a w zeta g, Decompose.Held σ0 m0 σ md x.1 x.2) : DecStatic a σ0 m0 w beta zeta σ g md := by
  obtain ⟨⟨hz, hz1, hz2, hz3⟩, ⟨hw, hw1⟩, hs, hp1, hp2, hp⟩ := h
  refine ⟨hz, hH (g 55, 24 * zeta.length) (by simp [staticRegs]), hz1, hz2, hz3, hw, hH (g 37, 24 * w.length) (by simp [staticRegs]), hw1, fun l hl ↦ ?_, hp1, hp2, hH (g 38, 16 * 2 ^ busBits) (by simp [staticRegs]), hp⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs l hl
  exact ⟨h1, h2, h3, hH (g (59 + 7 * l), 24 * (Decompose.sideW w l).length) (sideRegs_mem hl _ (by simp [sideRegs])), h4, h5, h6, hH (g (43 + 4 * l), 8 * ((lays a).getD l ⟨0, []⟩).offsets.length) (sideRegs_mem hl _ (by simp [sideRegs])), h7, h8⟩

/-- The data on ghosts that agree. -/
theorem StaticAt.congr {g' : Nat → BitVec 64} {d : DataMem} (h : StaticAt a m0 w beta zeta g d) (hg : ∀ i, 31 ≤ i → i < 144 → g' i = g i) : StaticAt a m0 w beta zeta g' d := by
  obtain ⟨hz, hw, hs, hp1, hp2, hp⟩ := h
  refine ⟨by rw [hg 55 (by decide) (by decide), hg 56 (by decide) (by decide), hg 54 (by decide) (by decide)]; exact hz, by rw [hg 37 (by decide) (by decide)]; exact hw, fun l hl ↦ ?_, by rw [hg 40 (by decide) (by decide)]; exact hp1,
    by rw [hg 38 (by decide) (by decide)]; exact hp2, by rw [hg 38 (by decide) (by decide)]; exact hp⟩
  rw [hg (57 + 7 * l) (by omega) (by omega), hg (58 + 7 * l) (by omega) (by omega), hg (59 + 7 * l) (by omega) (by omega), hg (60 + 7 * l) (by omega) (by omega), hg (61 + 7 * l) (by omega) (by omega), hg (62 + 7 * l) (by omega) (by omega),
    hg (63 + 7 * l) (by omega) (by omega), hg (43 + 4 * l) (by omega) (by omega), hg (44 + 4 * l) (by omega) (by omega), hg (45 + 4 * l) (by omega) (by omega)]
  exact hs l hl

/-- The data over a step that leaves its bytes, from another entry with the same arguments. -/
theorem StaticAt.keep (h : StaticAt a m0 w beta zeta g md.dmem) (hc : ∀ x ∈ staticRegs a w zeta g, RegKept md md' x.1 x.2) (h1 : ∀ l < 3, sideBlocks m0' l = sideBlocks m0 l) (h2 : stackArg m0' 4 = stackArg m0 4) : StaticAt a m0' w beta zeta g md'.dmem := by
  obtain ⟨⟨hz, hz1, hz2, hz3⟩, ⟨hw, hw1⟩, hs, hp1, hp2, hp⟩ := h
  have mz : (g 55, 24 * zeta.length) ∈ staticRegs a w zeta g := by simp [staticRegs]
  have mw : (g 37, 24 * w.length) ∈ staticRegs a w zeta g := by simp [staticRegs]
  have mp : (g 38, 16 * 2 ^ busBits) ∈ staticRegs a w zeta g := by simp [staticRegs]
  refine ⟨⟨esAt_keep (hc _ mz) hz, hz1, hz2, hz3⟩, ⟨esAt_keep (hc _ mw) hw, hw1⟩, fun l hl ↦ ?_, hp1, hp2, fun s hs16 ↦ ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, ⟨g6, g6'⟩, g7, g8⟩ := hs l hl
    have ma : (g (59 + 7 * l), 24 * (Decompose.sideW w l).length) ∈ staticRegs a w zeta g := sideRegs_mem hl _ (by simp [sideRegs])
    have mb : (g (43 + 4 * l), 8 * ((lays a).getD l ⟨0, []⟩).offsets.length) ∈ staticRegs a w zeta g := sideRegs_mem hl _ (by simp [sideRegs])
    exact ⟨by rw [h1 l hl]; exact g1, by rw [h1 l hl]; exact g2, esAt_keep (hc _ ma) g3, g4, g5, ⟨g6, fun i hi ↦ usizeAt_keep (hc _ mb) (by omega) (g6' i hi)⟩, g7, g8⟩
  · obtain ⟨g1, g2⟩ := hp s hs16
    have : 16 * s + 16 ≤ 16 * 2 ^ busBits := by omega
    refine ⟨?_, usizeAt_keep (hc _ mp) (by omega) g2⟩
    unfold pubAddr at g1 ⊢
    rw [h2]
    exact usizeAt_keep (hc _ mp) (by omega) g1

end

section
variable {c : Call} {o : Origin} {g : Nat → BitVec 64} {d : DataMem} {w zeta : List E} {beta : E}

theorem sideW_len {w : List E} (hw : w.length = 2 ^ busBits) (l : Nat) : (Decompose.sideW w l).length = 2 ^ busBits := by
  unfold Decompose.sideW
  split
  · simp only [countWeights, List.length_cons, List.length_replicate]
    rfl
  · exact hw

/-- **Each range of the data is in one of the blocks of the parts before.** -/
theorem LoopFrom.cover (ho : LoopFrom c o) (hG : ∀ j, LoopG j → g j = o.ghosts j) {m0 : MachineData} (h : StaticAt c.a m0 w beta zeta g d) : ∀ x ∈ staticRegs c.a w zeta g, ∃ j ∈ liveGhosts, x.1 = g j ∧ x.2 ≤ liveN c.a g j := by
  obtain ⟨⟨-, -, hz, -⟩, ⟨-, hw⟩, -⟩ := h
  have e : (2 : Nat) ^ busBits = 16 := rfl
  have side : ∀ l < 3, ∀ x ∈ sideRegs c.a w g l, ∃ j ∈ liveGhosts, x.1 = g j ∧ x.2 ≤ liveN c.a g j := fun l hl x hx ↦ by
    simp only [sideRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := ho.sideW l hl
      have hq := sideW_len hw l
      have hm : (if l = 2 then 33 else 37) ∈ liveGhosts := by split <;> decide
      refine ⟨if l = 2 then 33 else 37, hm, ?_, ?_⟩
      · rw [hG _ (liveGhosts_still _ hm), ← h1]
        exact hG _ (by unfold LoopG; omega)
      · dsimp only
        rw [hq, e]
        split <;> simp [liveN]
    · refine ⟨43 + 4 * l, by interval_cases l <;> decide, rfl, ?_⟩
      interval_cases l <;> simp [liveN]
  intro x hx
  simp only [staticRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((rfl | rfl | rfl) | hx) | hx) | hx
  · refine ⟨55, by decide, rfl, ?_⟩
    show 24 * zeta.length ≤ 24 * (g 54).toNat
    omega
  · exact ⟨37, by decide, rfl, by dsimp only; rw [hw]; simp [liveN, e]⟩
  · exact ⟨38, by decide, rfl, by dsimp only; simp [liveN, e]⟩
  · exact side 0 (by decide) x hx
  · exact side 1 (by decide) x hx
  · exact side 2 (by decide) x hx

end

section
variable [Kraken.Labels] {c : Call} {o : Origin} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} {d : MachineData} {pv : VecHdr} {sp sp1 sp' : Sponge} {bytes bytes1 bytes' : List UInt8}
  {g : Nat → BitVec 64} {w zeta : List E} {beta : E} {s : Nat} {Rs : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)} {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
  {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {fs : List (Array BusForm)} {cs : List ColumnClaim}

/-- **The facts of a cut of the loop, over a cut of the function as its entry.** -/
theorem Body.loopFacts (hE : AtEntry c) (ho : LoopFrom c o) (hb : Body c σ lines (psBlocks c pv ++ (W g ++ C g ++ L ++ liveB c.a g)) 0 d) (hs : Sent c pv sp1 bytes1 σ d) (hS : 48 ≤ c.S) (hag : ArgsG g (here c.m0 d)) (hG : ∀ j, LoopG j → g j = o.ghosts j)
    (h30 : g 30 = balancePs c.m0) (hM : DecModel c.a o w beta zeta sp bytes) (hSt : StaticAt c.a (here c.m0 d) w beta zeta g d.dmem) (hrun : transcriptRun (Rs (w, beta, zeta)) sp = some ((fs, cs), sp', bytes'))
    (h1 : sp1 = (O (w, beta, zeta) cs (sp', bytes')).1) (h2 : bytes1 = bytes ++ (O (w, beta, zeta) cs (sp', bytes')).2) (hC : ClaimsInP d.dmem (C g ++ L) L g cs) (hF : ∀ l < s, FormsIn d.dmem L (g (78 + l)) (fs.getD l #[]))
    (hO : ∀ l, s < l → l < 3 → SideOk d.dmem L (g (78 + l))) (hX : Exact d.dmem L g cs) (hQ : Q (w, beta, zeta) cs L g d) :
    PSideG c.rt c.S (countRt (W g ++ C g ++ L ++ liveB c.a g) σ) (here c.m0 d) (sentArgs c.a pv sp1 bytes1) o s Rs C W O Q g d := by
  have H := hE.home
  have hk := hb.call
  have hla := hk.la
  obtain ⟨freed, -, hD, -⟩ := hk.run
  have hnd := Whir.Open.own_nodup hk
  rw [List.nodup_append] at hnd
  obtain ⟨-, hndR, hdis⟩ := hnd
  rw [List.nodup_append] at hndR
  obtain ⟨-, -, hdisB⟩ := hndR
  set R := W g ++ C g ++ L ++ liveB c.a g with hR
  have inR : ∀ b ∈ R, b ∈ psBlocks c pv ++ R := fun b hb ↦ List.mem_append_right _ hb
  have live : ∀ b ∈ R, b ∈ σ.live := fun b hb ↦ hk.own.live b (inR b hb)
  have blkNew : ∀ b ∈ R, 0 < b.2 ∧ NewBlk (widen (sentArgs c.a pv sp1 bytes1) (countRt R σ)) (here c.m0 d) σ d b.1 b.2 := fun b hb ↦
    ⟨(hla.2.2 b (live b hb)).2.2.2.2.1, (hla.2.2 b (live b hb)).1, (hla.2.2 b (live b hb)).2.1, fun i hi ↦ ⟨.inl (.inl (.inr ⟨b, hb, inRange_lt' hi⟩)), hla.1 b (live b hb) i hi⟩⟩
  have hnw : ∀ b ∈ R, NoWrap b.1 b.2 := fun b hb ↦ (hla.2.2 b (live b hb)).2.1
  have inBlk : ∀ {q}, InBlk (W g ++ C g ++ L) q → ∃ b ∈ W g ++ C g ++ L, InRange b.1 b.2 q := fun {q} ⟨b, hb, h3, h4⟩ ↦ ⟨b, hb, (inRange_iff (hnw b (List.mem_append_left _ hb))).mpr ⟨h3, h4⟩⟩
  have hapart : (W g ++ C g ++ L).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := (List.pairwise_append.mp (List.pairwise_append.mp hk.own.apart).2.1).1
  have gB : ∀ j ∈ liveGhosts, (g j, liveN c.a g j) ∈ liveB c.a g := fun j hj ↦ List.mem_map.mpr ⟨j, hj, rfl⟩
  have gpos : ∀ j ∈ liveGhosts, 0 < liveN c.a g j := fun j hj ↦ (blkNew _ (List.mem_append_right _ (gB j hj))).1
  have cov := ho.cover hG hSt
  -- a byte of a block of the parts before is in no block of the loop's own
  have offB : ∀ j ∈ liveGhosts, ∀ i < liveN c.a g j, ¬ InBlk (W g ++ C g ++ L) (g j + BitVec.ofNat 64 i) := fun j hj i hi hx ↦ by
    obtain ⟨b, hb', hq⟩ := inBlk hx
    have e := own_eq hk (inR _ (List.mem_append_left _ hb')) (inR _ (List.mem_append_right _ (gB j hj))) hq (inRange_lt' hi)
    exact hdisB b hb' _ (gB j hj) e
  have zero : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  -- what the transcript keeps off
  have avoid : ∀ q, DecAvoid c.a w zeta g q → ∃ b ∈ liveB c.a g, InRange b.1 b.2 q := fun q hq ↦ by
    rcases hq with ⟨x, hx, i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨j, hj, e1, e2⟩ := cov x hx
      exact ⟨_, gB j hj, by rw [e1]; exact inRange_lt' (by show i < liveN c.a g j; omega)⟩
    · refine ⟨_, gB j hj, ?_⟩
      have := inRange_lt' (a := g j) (gpos j hj)
      rwa [zero] at this
  have psf : ∀ q, TranscriptTier.InRegions ((balancePs c.m0, TranscriptTier.psSize) :: psBlocks c pv) q → ¬ σ.own q ∧ ¬ scratchRet c.m0 c.S q ∧ (d.dmem.get? q).isSome ∧ ∀ b ∈ R, ¬ InRange b.1 b.2 q := fun q ⟨r, hr, hq⟩ ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · have hm : Mine c.S (balancePs c.m0) (psBlocks c pv ++ R) c.m0 q := .inr (.inl hq)
      exact ⟨fun hx ↦ (hk.mine H hS hm).2.1 (.inl hx), fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩, hb.mine_map hE hm, fun b hb hx ↦ hk.own_ps H (inR b hb) hx hq⟩
    · have hr' : r ∈ psBlocks c pv ++ R := List.mem_append_left _ hr
      refine ⟨fun hx ↦ hk.own_rt hr' hq (.inl hx), hk.own_stk H hr' hq, mapped_in (own_live hk hr').1 hq, fun b hb hx ↦ hdis r hr b hb (own_eq hk hr' (inR b hb) hq hx)⟩
  refine ⟨hk.df, fun _ _ ↦ rfl, hag, σ, ⟨hD.1.1, ⟨hla, hD.1.2.2, rfl, rfl⟩, fun q hq ↦ .inl (.inl (.inl hq))⟩,
    ⟨Kept.toRel (Kept.refl _), fun b hb _ ↦ List.mem_of_mem_filter hb, ⟨fun _ _ h ↦ h, fun b hb hb0 q hq ↦ ?_⟩, fun _ _ ↦ rfl⟩, w, beta, zeta, sp, bytes, hM, ?_, fun j hj ↦ ?_, fs, cs, sp', bytes', L, hrun,
    ⟨pv, ?_, h1 ▸ hs.1, fun q hq ↦ .inr (.inr hq), fun q hq ↦ ?_, hG⟩, ⟨fun x hx i hi ↦ ?_, fun j hj ↦ ?_⟩, ⟨hapart, fun b hb ↦ ⟨(blkNew b (List.mem_append_left _ hb)).1, (blkNew b (List.mem_append_left _ hb)).2, live b (List.mem_append_left _ hb)⟩⟩, hC, hF, ⟨hO, hX⟩, hQ⟩
  · have hbR : b ∈ R := Classical.byContradiction fun hx ↦ hb0 (List.mem_filter.mpr ⟨hb, decide_eq_true hx⟩)
    exact .inl (.inl (.inr ⟨b, hbR, hq⟩))
  · refine StaticAt.dec (a := c.a) hSt fun x hx ↦ ?_
    obtain ⟨j, hj, e1, e2⟩ := cov x hx
    have hj' := List.mem_append_right (W g ++ C g ++ L) (gB j hj)
    exact .inr ⟨liveN c.a g j, e2, e1 ▸ live _ hj', e1 ▸ (blkNew _ hj').2⟩
  · have hj' := List.mem_append_right (W g ++ C g ++ L) (gB j hj)
    exact ⟨liveN c.a g j, ⟨gpos j hj, rfl⟩, live _ hj', (blkNew _ hj').2⟩
  · rw [h30, ho.proof, ← h2, ← h1]
    exact hs.2
  · rw [h30] at hq
    obtain ⟨q1, q2, q3, q4⟩ := psf q hq
    refine ⟨q1, q2, q3, fun hx ↦ ?_⟩
    rcases hx with hx | hx
    · obtain ⟨b, hb', hx⟩ := inBlk hx
      exact q4 b (List.mem_append_left _ hb') hx
    · obtain ⟨b, hb', hx⟩ := avoid q hx
      exact q4 b (List.mem_append_right _ hb') hx
  · obtain ⟨j, hj, e1, e2⟩ := cov x hx
    rw [e1]
    exact offB j hj i (by omega)
  · have := offB j hj 0 (gpos j hj)
    rwa [zero] at this

end

#guard_axioms Body.loopFacts

end

end ProverAsm.Bus.X64.Balance.CutState
