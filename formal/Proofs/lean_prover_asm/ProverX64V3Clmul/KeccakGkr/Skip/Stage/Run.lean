module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.All
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Glue

/-!
# `SkipBlock::run` from `b51` to `b127` (x86-64)

The staging's 80 slice groups `g` (row `g / 16`, slice group `g % 16`), in order. The model's state
before slice group `g` is `pre g`, `SkipBlock::run`'s first `g` slice groups (`run_eq_pre`). At the
prologue of group `0` of slice group `g`, the box's sums are `pre g`'s (`At90`); `two_groups` runs
both of its `run_group`s to `b124` at `pre (g + 1)`'s, and the staging goes on to the next slice group's
prologue (`chain_next`) or, after the last, to `b127` (`chain_last`). `chain_init` is the first
staging, from `b51`. `stageSpec`: `StageSpec k`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt wordOf addrOf)
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- `SkipBlock::run`'s state before slice group `g`: the sums cleared, then the first `g` slice
groups. -/
def pre (sb : SkipBlock) (block : ℕ → BitVec 64) (g : ℕ) : SkipBlock :=
  (List.range g).foldl (fun s i ↦ SkipBlock.runSlices embedR block (i / 16) s (i % 16))
    { sb with acc := fun _ _ ↦ Ymm.zero }

/-- **At `b127`** with the sums `A`, memory kept as `StageSpec` says. -/
def Done127 [Host] (k : Nat) (m0 : MachineData) (F box : BitVec 64) (A : ℕ → ℕ → Ymm)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b127Offset) ∧ reg st.data .rsp = F ∧ reg st.data .r15 = box ∧
    AccW st.data.dmem box A ∧ KeptFrom F box m0 st.data

end

public section

/-! ## The model, slice group by slice group -/

theorem pre_succ (sb : SkipBlock) (block : ℕ → BitVec 64) (g : ℕ) :
    pre sb block (g + 1) = SkipBlock.runSlices embedR block (g / 16) (pre sb block g) (g % 16) := by
  simp only [pre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A slice group: its packs staged, then its two groups. -/
theorem runSlices_eq (block : ℕ → BitVec 64) (M : SkipBlock) (r zs : ℕ) :
    SkipBlock.runSlices embedR block r M zs =
      ((({ M with packs := staged embedR block r zs } : SkipBlock).runGroup 0
        (wload M.weights r zs)).runGroup 1 (wload M.weights r zs)) := rfl

theorem pre_weights (sb : SkipBlock) (block : ℕ → BitVec 64) (g : ℕ) :
    (pre sb block g).weights = sb.weights := by
  induction g with
  | zero => rfl
  | succ g ih => rw [pre_succ, runSlices_eq]; exact ih

/-- **`SkipBlock::run` is its 80 slice groups.** -/
theorem run_eq_pre (sb : SkipBlock) (block : ℕ → BitVec 64) : sb.run embedR block = pre sb block 80 := by
  have hrow : ∀ r zs, zs ≤ 16 →
      (List.range zs).foldl (SkipBlock.runSlices embedR block r) (pre sb block (16 * r)) =
        pre sb block (16 * r + zs) := by
    intro r zs
    induction zs with
    | zero => intro _; simp
    | succ zs ih =>
      intro hzs
      have e := pre_succ sb block (16 * r + zs)
      rw [show (16 * r + zs) / 16 = r by omega, show (16 * r + zs) % 16 = zs by omega] at e
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, ← Nat.add_assoc, e]
  have hrun : ∀ r, (List.range r).foldl (SkipBlock.runRow embedR block)
      { sb with acc := fun _ _ ↦ Ymm.zero } = pre sb block (16 * r) := by
    intro r
    induction r with
    | zero => simp [pre]
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, SkipBlock.runRow,
        hrow r 16 le_rfl, show 16 * (r + 1) = 16 * r + 16 by ring]
  rw [SkipBlock.run, hrun 5]

/-! ## The slice groups' order -/

theorem nextGroup_eq {g : ℕ} (hg : g + 1 < 80) :
    nextGroup (g / 16) (g % 16) = some ((g + 1) / 16, (g + 1) % 16) := by
  unfold nextGroup
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> omega
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> omega
  · omega

theorem nextGroup_bound {r zs r' zs' : ℕ} (hr : r < 5) (hzs : zs < 16)
    (hn : nextGroup r zs = some (r', zs')) : r' < 5 ∧ zs' < 16 := by
  unfold nextGroup at hn
  split_ifs at hn <;> cases hn <;> omega

/-! ## The staging between the `run_group`s -/

/-- A word of zero bytes. -/
theorem rd_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    rd d a = 0 := by
  have : wordOf d a 8 = 0 := by
    unfold wordOf
    rw [List.map_congr_left (g := fun _ ↦ 0) fun i hi ↦ by rw [h i (List.mem_range.mp hi)]; simp]
    simp
  rw [rd, this]
  rfl

section
variable [Host] {C : Conf} {k : Nat} {m0 : MachineData} {F box blk : BitVec 64} {wb : ℕ → BitVec 64}
  {sb : SkipBlock} {block : ℕ → BitVec 64}

/-- **At `b90`**: from the template the staging started at and the one it ended at, the prologue of group `half` of
`(r, zs)`, given what the start read. -/
theorem chain_to90 (hin : StageIn m0 F box blk wb sb block) {T : CutT} {r zs half : Nat} (hr5 : r < 5)
    (hzs : zs < 16) {pk : ℕ → ℕ → ℕ → BitVec 64} (st : MachineState) (hrsp : reg st.data .rsp = F) (hr15 : reg st.data .r15 = box)
    (hkept : KeptFrom F box m0 st.data)
    (hA : AtCut slay T (Vread st.data.dmem (geoOf F box blk wb) pk) st.data)
    (hway : Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b90Offset) ∧ ∃ Te, End90 T Te r zs half ∧ AtCut slay Te (Vread st.data.dmem (geoOf F box blk wb) pk) st'.data ∧
      Keeps slay (Vread st.data.dmem (geoOf F box blk wb) pk) st.data st'.data) st) {A : ℕ → ℕ → Ymm}
    (hacc : ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4,
      Vread st.data.dmem (geoOf F box blk wb) pk (788 + (16 * p + 4 * kk + s)) = A p kk s)
    (hpk : ∀ x < 5, ∀ q < 32, ∀ s < 4, Vread st.data.dmem (geoOf F box blk wb) pk
      (if half == 0 then packVar x q s else 788 + packOff x q s / 8) = staged embedR block r zs x q s)
    (hstk : ∀ x < 5, ∀ kk < 3, ∀ j : Fin 4, Vread st.data.dmem (geoOf F box blk wb) pk
      (if half == 0 then wVar kk (posOf r zs x + j) else (wStackOff x kk + 8 * j) / 8) =
        wload sb.weights r zs x kk j) :
    Eventually C.tr (At90 k m0 F box sb.weights embedR block r zs half A) st := by
  refine hway.monoR
    fun st' ⟨hpc', Te, hend, hA', hk⟩ ↦ ?_
  have hsk := skept_slay (G := geoOf F box blk wb) hin.frN hin.frAl hrsp hr15 hA hA' hk hend.1
    fun w hw ↦ mem_need90 hend.2.2.2.2 (by
      rcases List.mem_append.mp hw with h | h
      exacts [.inr (.inl h), .inr (.inr (.inl h))])
  exact at90_of_end hend hA' hk hpc' hrsp hr15 hr5 hzs hacc hpk hstk
    (hkept.trans hsk hk.2.2.2.1 hk.2.2.2.2.2 hk.2.2.2.2.1)

/-- **At `b127`**, from the same. -/
theorem chain_to127 (hin : StageIn m0 F box blk wb sb block) {T : CutT} {pk : ℕ → ℕ → ℕ → BitVec 64}
    (st : MachineState) (hrsp : reg st.data .rsp = F)
    (hr15 : reg st.data .r15 = box) (hkept : KeptFrom F box m0 st.data)
    (hA : AtCut slay T (Vread st.data.dmem (geoOf F box blk wb) pk) st.data)
    (hway : Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b127Offset) ∧ ∃ Te, End127 T Te ∧ AtCut slay Te (Vread st.data.dmem (geoOf F box blk wb) pk) st'.data ∧
      Keeps slay (Vread st.data.dmem (geoOf F box blk wb) pk) st.data st'.data) st) {A : ℕ → ℕ → Ymm}
    (hacc : ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4,
      Vread st.data.dmem (geoOf F box blk wb) pk (788 + (16 * p + 4 * kk + s)) = A p kk s) :
    Eventually C.tr (Done127 k m0 F box A) st := by
  refine hway.monoR
    fun st' ⟨hpc', Te, hend, hA', hk⟩ ↦ ?_
  have hsk := skept_slay (G := geoOf F box blk wb) hin.frN hin.frAl hrsp hr15 hA hA' hk hend.1
    fun w hw ↦ mem_need127 hend.2 (by
      rcases List.mem_append.mp hw with h | h
      exacts [.inl h, .inr (.inl h)])
  obtain ⟨hrsp', hr15'⟩ := slay_at_regs hk.1
  refine ⟨hpc', hrsp'.trans hrsp, hr15'.trans hr15, ?_,
    hkept.trans hsk hk.2.2.2.1 hk.2.2.2.2.2 hk.2.2.2.2.1⟩
  have := accW_of hA' (fun w hw ↦ mem_need127 hend.2 (.inr (.inr hw))) hacc
  rwa [hr15'.trans hr15] at this

/-- The sums at `b124`, read off. -/
theorem acc_of124 {r zs half : Nat} {A : ℕ → ℕ → Ymm} {st : MachineState}
    (h : At124 k m0 F box sb.weights embedR block r zs half A st) (pk : ℕ → ℕ → ℕ → BitVec 64) :
    ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4,
      Vread st.data.dmem (geoOf F box blk wb) pk (788 + (16 * p + 4 * kk + s)) = A p kk s := by
  intro p hp kk hkk s
  rw [Vread_box (by omega), show 8 * (16 * p + 4 * kk + s) = 128 * p + 32 * kk + 8 * s by omega]
  exact rd_of_wordAt (h.acc p hp kk hkk s)

omit [Host] in
/-- The packs' variables are the block's embeddings, by their value. -/
theorem packsV_of {d : DataMem} {r zs : Nat} : PacksV (Vread d (geoOf F box blk wb) (staged embedR block r zs)) block r zs := by
  intro x hx s hs q hq
  rw [Vread_pack hx hq hs]
  show (embedR (words block (rowPositions r (4 * zs) x + s)) q).setWidth 64 = (embedR (words block (embPos r zs (4 * x + s))) q).setWidth 64
  rw [show rowPositions r (4 * zs) x + s = embPos r zs (4 * x + s) by unfold rowPositions embPos; omega]

/-- **From group `0` to group `1`** of slice group `(r, zs)`. -/
theorem chain_mid (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {r zs : Nat}
    (hr5 : r < 5) (hzs : zs < 16) {A : ℕ → ℕ → Ymm} (st : MachineState)
    (h : At124 k m0 F box sb.weights embedR block r zs 0 A st) (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    Eventually C.tr (At90 k m0 F box sb.weights embedR block r zs 1 A) st := by
  let pk : ℕ → ℕ → ℕ → BitVec 64 := fun _ _ _ ↦ 0
  have hA := atCut_T124 hin hr5 hzs (by decide) h pk
  refine chain_to90 hin hr5 hzs (pk := pk) st h.rsp h.r15 h.kept hA
    (mid_ok hp (midB_all r hr5 zs hzs) (startOk_std (lits124_ok (by decide))) N124_sub baseR_124 (oldW_std (lits124_ok (by decide))) h.pc hA (slay_rgIn (G := geoOf F box blk wb) h.rsp h.r15 hC hCr)) (acc_of124 h pk)
    (fun x hx q hq s hs ↦ ?_) fun x hx kk hkk j ↦ ?_
  · show Vread _ _ pk (788 + packOff x q s / 8) = _
    rw [Vread_box (by unfold packOff; omega),
      show 8 * (packOff x q s / 8) = packOff x q s by unfold packOff; omega]
    exact rd_of_wordAt (h.packs x hx q hq s hs)
  · show Vread _ _ pk ((wStackOff x kk + 8 * j) / 8) = _
    have ho : wStackOff x kk % 8 = 0 ∧ wStackOff x kk + 32 ≤ 6304 :=
      (show ∀ x < 5, ∀ kk < 3, wStackOff x kk % 8 = 0 ∧ wStackOff x kk + 32 ≤ 6304 by decide) x hx kk hkk
    rw [Vread_frame (by omega), show 8 * ((wStackOff x kk + 8 * j) / 8) = wStackOff x kk + 8 * j by omega]
    exact rd_of_wordAt (h.stk x hx kk hkk j)

omit [Host] in
/-- A new slice group's packs and weights, read off. -/
theorem fresh_pk {d : DataMem} (pk : ℕ → ℕ → ℕ → BitVec 64) {r zs half : Nat} (hh : half = 0)
    (hV : ∀ x < 5, ∀ q < 32, ∀ s < 4, pk x q s = staged embedR block r zs x q s) :
    ∀ x < 5, ∀ q < 32, ∀ s < 4, Vread d (geoOf F box blk wb) pk
      (if half == 0 then packVar x q s else 788 + packOff x q s / 8) = staged embedR block r zs x q s := by
  intro x hx q hq s hs
  subst hh
  exact (Vread_pack hx hq hs).trans (hV x hx q hq s hs)

theorem fresh_stk (hin : StageIn m0 F box blk wb sb block) {d : DataMem} (hs : SKept F box m0.dmem d)
    (pk : ℕ → ℕ → ℕ → BitVec 64) {r zs half : Nat} (hr5 : r < 5) (hzs : zs < 16) (hh : half = 0) :
    ∀ x < 5, ∀ kk < 3, ∀ j : Fin 4, Vread d (geoOf F box blk wb) pk
      (if half == 0 then wVar kk (posOf r zs x + j) else (wStackOff x kk + 8 * j) / 8) =
        wload sb.weights r zs x kk j := by
  intro x hx kk hkk j
  subst hh
  show Vread d _ pk (wVar kk (posOf r zs x + j)) = _
  rw [Vread_weight hin hs pk hkk (by unfold posOf; omega)]
  rfl

/-- **From slice group `(r, zs)` to the next**, `(r', zs')`. -/
theorem chain_next (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {r zs r' zs' : Nat}
    (hr5 : r < 5) (hzs : zs < 16) (hn : nextGroup r zs = some (r', zs')) {A : ℕ → ℕ → Ymm}
    (st : MachineState) (h : At124 k m0 F box sb.weights embedR block r zs 1 A st) (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    Eventually C.tr (At90 k m0 F box sb.weights embedR block r' zs' 0 A) st := by
  obtain ⟨hr5', hzs'⟩ := nextGroup_bound hr5 hzs hn
  let pk := staged embedR block r' zs'
  have hA := atCut_T124 hin hr5 hzs (by decide) h pk
  have hhead := headB_all r hr5 zs hzs
  simp only [nextHeadB, hn] at hhead
  exact chain_to90 hin hr5' hzs' (pk := pk) st h.rsp h.r15 h.kept hA
    (fresh_ok hp bodiesOk hr5' hzs' hhead (startOk_std (lits124_ok (by decide))) hdrL_hdrW N124_sub baseR_124 rfl (freshW_std (lits124_ok (by decide)) hr5' hzs') packsV_of
      (by rw [← b124_eq]; exact h.pc) (blockAt_of hin h.kept.1 pk) hA (slay_rgIn (G := geoOf F box blk wb) h.rsp h.r15 hC hCr)) (acc_of124 h pk)
    (fresh_pk pk rfl fun _ _ _ _ _ _ ↦ rfl) (fresh_stk hin h.kept.1 pk hr5' hzs' rfl)

/-- **After the last slice group**, `b127`. -/
theorem chain_last (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {r zs : Nat}
    (hr5 : r < 5) (hzs : zs < 16) (hn : nextGroup r zs = none) {A : ℕ → ℕ → Ymm} (st : MachineState)
    (h : At124 k m0 F box sb.weights embedR block r zs 1 A st) (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    Eventually C.tr (Done127 k m0 F box A) st := by
  obtain ⟨rfl, rfl⟩ : r = 4 ∧ zs = 15 := by
    unfold nextGroup at hn
    split_ifs at hn
    omega
  have hA := atCut_T124 hin hr5 hzs (by decide) h fun _ _ _ ↦ 0
  exact chain_to127 hin st h.rsp h.r15 h.kept hA
    (end_ok hp endB_ok (startOk_std (lits124_ok (by decide))) N124_sub baseR_124 (oldW_std (lits124_ok (by decide))) h.pc hA (slay_rgIn (G := geoOf F box blk wb) h.rsp h.r15 hC hCr)) (acc_of124 h _)

/-- **The first staging**, from `b51` to the first slice group's prologue, the sums zero. -/
theorem chain_init (hp : Placed code k) {st : MachineState} (hin : StageIn st.data F box blk wb sb block)
    (hpc : st.pc = Host.addrOf (k + b51Offset)) (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    Eventually C.tr (At90 k st.data F box sb.weights embedR block 0 0 0
      (pre sb block 0).acc) st := by
  let pk := staged embedR block 0 0
  have hA := atCut_T51 hin pk
  have hl : ∀ w ∈ ([] : List Write), LitOk w := fun w hw ↦ absurd hw List.not_mem_nil
  refine chain_to90 hin (by decide) (by decide) (pk := pk) st hin.rsp hin.r15
    ⟨SKept.refl _ _ _, fun _ h ↦ h, rfl, hin.df⟩ hA
    (fresh_ok hp bodiesOk (by decide) (by decide) headB_51 (startOk_std hl) hdrL_hdrW N51_sub regs_51 rfl (freshW_std hl (by decide) (by decide)) packsV_of
      (by rw [← b51_eq]; exact hpc) (blockAt_of hin (SKept.refl _ _ _) pk) hA (slay_rgIn (G := geoOf F box blk wb) hin.rsp hin.r15 hC hCr))
    (fun p hp kk hkk s ↦ ?_) (fresh_pk pk rfl fun _ _ _ _ _ _ ↦ rfl)
    (fresh_stk hin (SKept.refl _ _ _) pk (by decide) (by decide) rfl)
  rw [Vread_box (by omega)]
  exact rd_zero fun i hi ↦ by rw [addr_add]; exact hin.acc0 _ (by omega)

/-- **Both groups of slice group `g`**: from the prologue of group `0` at `pre g`'s sums, `b124`
after group `1` at `pre (g + 1)`'s. -/
theorem two_groups (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {g : Nat} (hg : g < 80)
    (st : MachineState) (h : At90 k m0 F box sb.weights embedR block (g / 16) (g % 16) 0 (pre sb block g).acc st) (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    Eventually C.tr
      (At124 k m0 F box sb.weights embedR block (g / 16) (g % 16) 1 (pre sb block (g + 1)).acc) st := by
  have hr5 : g / 16 < 5 := by omega
  have hzs : g % 16 < 16 := Nat.mod_lt _ (by decide)
  have hw := pre_weights sb block g
  rw [pre_succ]
  generalize pre sb block g = M at h hw ⊢
  rw [runSlices_eq, show wload M.weights = wload sb.weights by rw [hw]]
  refine (group_step hp hin (half := 0) (by decide) tendOk_all.1
    (Mdl := { M with packs := staged embedR block (g / 16) (g % 16) })
    (fun _ _ _ _ _ _ ↦ rfl) st h hC hCr).bindR fun st1 h1 ↦ ?_
  exact (chain_mid hp hin hr5 hzs st1 h1 hC hCr).bindR fun st2 h2 ↦
    group_step hp hin (half := 1) (by decide) tendOk_all.2 (fun _ _ _ _ _ _ ↦ rfl) st2 h2 hC hCr

/-- **The slice groups from `g` on.** -/
theorem loop (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    ∀ d g, g + d = 79 → ∀ st : MachineState,
      At90 k m0 F box sb.weights embedR block (g / 16) (g % 16) 0 (pre sb block g).acc st →
      Eventually C.tr (Done127 k m0 F box (pre sb block 80).acc) st := by
  intro d
  induction d with
  | zero =>
    intro g hg st h
    obtain rfl : g = 79 := by omega
    exact (two_groups hp hin (by decide) st h hC hCr).bindR fun st1 h1 ↦
      chain_last hp hin (by decide) (by decide) rfl st1 h1 hC hCr
  | succ d ih =>
    intro g hg st h
    refine (two_groups hp hin (by omega) st h hC hCr).bindR fun st1 h1 ↦ ?_
    exact (chain_next hp hin (by omega) (Nat.mod_lt _ (by decide)) (nextGroup_eq (by omega)) st1 h1 hC hCr).bindR
      fun st2 h2 ↦ ih (g + 1) (by omega) st2 h2

/-- **`SkipBlock::run` from `b51` to `b127`**, in each run that may write its frame and its box. -/
theorem stageSpecW (hp : Placed code k) : StageSpecW C k := by
  intro st F box blk wb sb block hpc hin hC hCr
  refine (chain_init hp hin hpc hC hCr).bindR fun st1 h1 ↦ (loop hp hin hC hCr 79 0 rfl st1 h1).monoR fun st' h ↦ ?_
  obtain ⟨hpc', hrsp, hr15, hacc, hs, hkd, hrbp, hdf⟩ := h
  refine ⟨hpc', hrsp, hr15, hrbp, hdf, ?_, hkd, hs⟩
  rw [run_eq_pre]
  exact hacc

/-- **`SkipBlock::run` from `b51` to `b127`**, in the program's own run. -/
theorem stageSpec (hp : Placed code k) : StageSpec k := fun st F box blk wb sb block hpc hin ↦
  stageSpecW (C := .all) hp st F box blk wb sb block hpc hin (fun _ _ ↦ ⟨trivial, trivial⟩) fun _ _ ↦ trivial

end

end

#guard_axioms stageSpec

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
