module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Step

/-!
# The staging's chains between the `run_group`s (x86-64)

`at90_of_end`: at the end of a chain to `b90` (`End90`), the machine is at the prologue of the next
group (`At90`), given the values the chain's start read (`V`): the sums, and the packs and the
row's weights (a new slice group's from the block and the weights, else the box's and the
frame's). `atCut_T124`, `atCut_T51`: the machine is at the chains' first templates, its variables
read off.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt WordAt.of_agree wordOf addrOf)
open ProverAsm.Model.KeccakGkr.Clmul

public section

/-- A word of `need90` is a word of the chain's end. -/
theorem mem_need90 {T Te : CutT} {r zs half : Nat} (h : ∀ w ∈ need90 T r zs half, w ∈ Te.words)
    {w : Write} (hw : w ∈ litW90 r zs half ∨ w ∈ keepW T ∨ w ∈ hdrW T ∨ w ∈ accW ∨
      w ∈ packW (half == 0) ∨ w ∈ stackW (half == 0) r zs) : w ∈ Te.words := by
  refine h w (List.mem_mergeSort.mpr ?_)
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hw))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hw))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))
  · exact List.mem_append_left _ (List.mem_append_right _ hw)
  · exact List.mem_append_right _ hw

theorem mem_need127 {T Te : CutT} (h : ∀ w ∈ need127 T, w ∈ Te.words) {w : Write}
    (hw : w ∈ keepW T ∨ w ∈ hdrW T ∨ w ∈ accW) : w ∈ Te.words := by
  refine h w (List.mem_mergeSort.mpr ?_)
  rcases hw with hw | hw | hw
  · exact List.mem_append_left _ (List.mem_append_left _ hw)
  · exact List.mem_append_left _ (List.mem_append_right _ hw)
  · exact List.mem_append_right _ hw

section
variable [Kraken.Labels]

/-- A variable word of a template as memory, its variable's value. -/
theorem var_wordAt {L : Layout} {T : CutT} {V : Nat → BitVec 64} {m : MachineData} (h : AtCut L T V m)
    {r o v : Nat} (hw : (⟨r, o, 8, .var v⟩ : Write) ∈ T.words) :
    WordAt m.dmem ((L.env m V).base r + BitVec.ofNat 64 o) 8 (V v).toNat := h.wordAt hw

/-- The sums of the chain's end, the values the start read. -/
theorem accW_of {T : CutT} {V : Nat → BitVec 64} {m : MachineData} (h : AtCut slay T V m)
    (hw : ∀ w ∈ accW, w ∈ T.words) {A : ℕ → ℕ → Ymm}
    (hA : ∀ p < 130, ∀ k < 4, ∀ s : Fin 4, V (788 + (16 * p + 4 * k + s)) = A p k s) :
    AccW m.dmem (reg m .r15) A := by
  intro p hp k hk s
  have hm : (⟨1, 8 * (16 * p + 4 * k + s), 8, .var (788 + (16 * p + 4 * k + s))⟩ : Write) ∈ T.words :=
    hw _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩)
  have := var_wordAt h hm
  rwa [slay_base1, show 8 * (16 * p + 4 * k + s) = 128 * p + 32 * k + 8 * s by omega, hA p hp k hk s] at this

end


section
variable [Host] {k : Nat}

theorem jtAddr0 : jtAddr 0 = (Kraken.Labels.label! jt0).toBitVec := rfl

/-- **At the end of a chain to `b90`**, the prologue of group `half` of `(r, zs)`, from the values
`V` the chain's start read. -/
theorem at90_of_end {m0 : MachineData} {F box : BitVec 64} {weights : ℕ → Array (BitVec 64)}
    {block : ℕ → BitVec 64} {T Te : CutT} {r zs half : Nat} {V : Nat → BitVec 64}
    {st st' : MachineState} (hend : End90 T Te r zs half)
    (hA' : AtCut slay Te V st'.data) (hk : Keeps slay V st.data st'.data)
    (hpc : st'.pc = Host.addrOf (k + b90Offset)) (hrsp : reg st.data .rsp = F)
    (hr15 : reg st.data .r15 = box) (hr5 : r < 5) (hzs : zs < 16) {A : ℕ → ℕ → Ymm}
    (hacc : ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4, V (788 + (16 * p + 4 * kk + s)) = A p kk s)
    (hpk : ∀ x < 5, ∀ q < 32, ∀ s < 4,
      V (if half == 0 then packVar x q s else 788 + packOff x q s / 8) = staged embedR block r zs x q s)
    (hstk : ∀ x < 5, ∀ kk < 3, ∀ j : Fin 4,
      V (if half == 0 then wVar kk (posOf r zs x + j) else (wStackOff x kk + 8 * j) / 8) =
        wload weights r zs x kk j)
    (hkept : KeptFrom F box m0 st'.data) :
    At90 k m0 F box weights embedR block r zs half A st' := by
  obtain ⟨-, h14, h10, hrax, hsub⟩ := hend
  obtain ⟨hrsp', hr15'⟩ := slay_at_regs hk.1
  have hF : reg st'.data .rsp = F := hrsp'.trans hrsp
  have hB : reg st'.data .r15 = box := hr15'.trans hr15
  have hb0 : (slay.env st'.data V).base 0 = F := (slay_base0 _ _).trans hF
  have hlit : ∀ w ∈ litW90 r zs half, w ∈ Te.words := fun w hw ↦ mem_need90 hsub (.inl hw)
  have hl : ∀ o x, (⟨0, o, 8, .lit x⟩ : Write) ∈ litW90 r zs half → x < 2 ^ 64 →
      WordAt st'.data.dmem (F + BitVec.ofNat 64 o) 8 x := fun o x hm hx ↦ by
    have := lit_wordAt hA' (hlit _ hm) hx
    rwa [hb0] at this
  refine ⟨hpc, hF, hB, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, fun x hx q hq s hs ↦ ?_,
    fun x hx kk hkk j ↦ ?_, hkept⟩
  · exact (hA'.reg h14).trans rfl
  · exact (hA'.reg h10).trans rfl
  · cases hl' : Te.regs.lookup .rax with
    | none => rw [hl'] at hrax; cases hrax
    | some v =>
      rw [hl'] at hrax
      rw [show reg st'.data .rax = _ from hA'.reg hl']
      exact lowByte_sound hrax
  · exact hl 8 _ (by simp [litW90, slotBase]) (by unfold slotBase; omega)
  · exact hl 496 _ (by simp [litW90]) (by omega)
  · exact hl 504 _ (by simp [litW90]) (by omega)
  · exact hl 512 _ (by simp [litW90]) (by omega)
  · exact hl 520 _ (by simp [litW90]) (by omega)
  · have := accW_of hA' (fun w hw ↦ mem_need90 hsub (.inr (.inr (.inr (.inl hw))))) hacc
    rwa [hB] at this
  · have hm : (⟨1, packOff x q s, 8, .var (if half == 0 then packVar x q s else 788 + packOff x q s / 8)⟩ :
        Write) ∈ Te.words := mem_need90 hsub (.inr (.inr (.inr (.inr (.inl (by
          simp only [packW, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨x, hx, q, hq, s, hs, rfl⟩))))))
    have := var_wordAt hA' hm
    rwa [slay_base1, hB, hpk x hx q hq s hs] at this
  · have hm : (⟨0, wStackOff x kk + 8 * j, 8,
        .var (if half == 0 then wVar kk (posOf r zs x + j) else (wStackOff x kk + 8 * j) / 8)⟩ :
        Write) ∈ Te.words := mem_need90 hsub (.inr (.inr (.inr (.inr (.inr (by
          simp only [stackW, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨x, hx, kk, hkk, j, j.isLt, rfl⟩))))))
    have := var_wordAt hA' hm
    rwa [hb0, hstk x hx kk hkk j] at this

end

/-! ## Memory the staging keeps -/

/-- A byte `F + x` at offset `x - c` of the range at `F + c`. -/
theorem inRange_add (F : BitVec 64) {c x n : Nat} (h1 : c ≤ x) (h2 : x < c + n) (hx : x - c < 2 ^ 64) :
    InRange (F + BitVec.ofNat 64 c) n (F + BitVec.ofNat 64 x) := by
  unfold InRange
  rw [show x = c + (x - c) by omega, ← addr_add, add_sub_cancel_left, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx]
  omega

/-- A byte of a region apart from the frame and the box, kept. -/
theorem skept_apart {F box : BitVec 64} {d0 d : DataMem} (hs : SKept F box d0 d)
    (hFN : NoWrap (F - 8#64) 33896) (hbN : NoWrap box 30112) {b : BitVec 64} {l : Nat}
    (hbl : NoWrap b l) (h1 : Apart (F - 8#64) 33896 b l) (h2 : Apart box 30112 b l) {j : Nat}
    (hj : j < l) : d.get? (b + BitVec.ofNat 64 j) = d0.get? (b + BitVec.ofNat 64 j) :=
  hs _ (fun h ↦ not_inRange_of_apart hbN hbl h2 hj (InRange.mono h (by norm_num)))
    fun h ↦ not_inRange_of_apart hFN hbl h1 hj h.1

/-- A word of a region apart from the frame and the box, kept. -/
theorem wordAt_apart {F box : BitVec 64} {d0 d : DataMem} (hs : SKept F box d0 d)
    (hFN : NoWrap (F - 8#64) 33896) (hbN : NoWrap box 30112) {b : BitVec 64} {l : Nat}
    (hbl : NoWrap b l) (h1 : Apart (F - 8#64) 33896 b l) (h2 : Apart box 30112 b l) {o v : Nat}
    (hw : WordAt d0 (b + BitVec.ofNat 64 o) 8 v) (ho : o + 8 ≤ l) : WordAt d (b + BitVec.ofNat 64 o) 8 v :=
  WordAt.of_agree hw fun i hi ↦ by
    rw [addr_add]; exact skept_apart hs hFN hbN hbl h1 h2 (by omega)

/-- A literal word's bytes, from the word. -/
theorem lit_bytes [Kraken.Labels] {env : Env} {d : DataMem} {F : BitVec 64} {o n x : Nat}
    (h : WordAt d (F + BitVec.ofNat 64 o) n x) (hx : x < 2 ^ 64) :
    ∀ i < n, d.get? (F + BitVec.ofNat 64 (o + i)) = some (byteOf ((Sym.lit x).eval env) i) :=
  fun _ hi ↦ by rw [← addr_add]; exact byte_wordAt h hx hi

/-- The masks' bytes, word by word. -/
theorem mask_bytes : ∀ i < 8, ∀ t < 8, maskBytes[8 * i + t]? =
    some (byteOf (BitVec.ofNat 64 (if i < 4 then 0xff00ff00ff00ff00 else 0x00ff00ff00ff00ff)) t) := by
  decide

theorem litW_slot : ∀ hf : ℕ, hf < 2 → litW (64 * (hf : Int) - 16) = .lit (slotBase hf) := by decide

section
variable [Host] {m0 : MachineData} {F box blk : BitVec 64} {wb : ℕ → BitVec 64}
  {sb : SkipBlock} {block : ℕ → BitVec 64}

/-- **A byte of the frame's words a task keeps** (`StageKeep`), kept. -/
theorem skept_keep (hin : StageIn m0 F box blk wb sb block) {d : DataMem} (hs : SKept F box m0.dmem d)
    {x : Nat} (hx : x < 33888) (hk : StageKeep F (F + BitVec.ofNat 64 x)) :
    d.get? (F + BitVec.ofNat 64 x) = m0.dmem.get? (F + BitVec.ofNat 64 x) := by
  refine hs _ (fun h ↦ ?_) fun h ↦ h.2 hk
  rw [frame_in hin.frN hin.frAl hx] at h
  exact not_inRange_of_apart hin.boxN hin.frN (Apart.symm' hin.frBox) (by omega)
    (InRange.mono h (by norm_num))

/-- The block at its variable, in memory kept as `StageSpec` says. -/
theorem blockAt_of (hin : StageIn m0 F box blk wb sb block) {m : MachineData}
    (hs : SKept F box m0.dmem m.dmem) (pk : ℕ → ℕ → ℕ → BitVec 64) :
    BlockAt (Vread m.dmem (geoOf F box blk wb) pk) block m := fun i hi ↦ by
  rw [Vread_blk]
  exact wordAt_apart hs hin.frN hin.boxN hin.blkN hin.frBlk hin.boxBlk (hin.block i hi) (by omega)

/-- A weight's word read off memory kept as `StageSpec` says. -/
theorem Vread_weight (hin : StageIn m0 F box blk wb sb block) {d : DataMem} (hs : SKept F box m0.dmem d)
    (pk : ℕ → ℕ → ℕ → BitVec 64) {c t : Nat} (hc : c < 3) (ht : t < 1600) :
    Vread d (geoOf F box blk wb) pk (wVar c t) = (sb.weights c).getD t 0 := by
  rw [Vread_w hc ht]
  exact rd_of_wordAt (wordAt_apart hs hin.frN hin.boxN (hin.wM c hc).2 (hin.frW c hc) (hin.boxW c hc)
    (hin.w c hc t ht) (by omega))

/-- The frame's constant words, the block's address and the masks, in memory kept as `StageSpec`
says. -/
theorem frameConst_ok (hin : StageIn m0 F box blk wb sb block) {m : MachineData}
    (hs : SKept F box m0.dmem m.dmem) (pk : ℕ → ℕ → ℕ → BitVec 64) {w : Write}
    (hw : w ∈ (⟨0, 528, 8, .ptr 5 0⟩ : Write) :: maskWords) :
    w.r = 0 ∧ ∀ i < w.n, m.dmem.get? (F + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (slay.env m (Vread m.dmem (geoOf F box blk wb) pk))) i) := by
  rcases List.mem_cons.mp hw with rfl | hw
  · refine ⟨rfl, fun i hi ↦ ?_⟩
    simp only at hi ⊢
    rw [skept_keep hin hs (by omega) (.inr (.inr (.inr (.inl (inRange_add F (by omega) (by omega)
      (by omega)))))), ← addr_add, byte_wordAt hin.blkW blk.isLt hi, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    show _ = some (byteOf ((slay.env m _).base 5 + BitVec.ofInt 64 0) i)
    rw [Env.base_eq (slay_region5 m), Vread_blk]
    simp [geoOf]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hj
    refine ⟨rfl, fun i hi ↦ ?_⟩
    simp only at hi ⊢
    rw [skept_keep hin hs (by omega) (.inr (.inr (.inr (.inr (inRange_add F (by omega) (by omega)
      (by omega)))))), show 3680 + 8 * j + i = 3680 + (8 * j + i) by omega, ← addr_add,
      hin.masks (8 * j + i) (by simp [maskBytes]; omega)]
    have hm := mask_bytes j hj i hi
    rw [List.getElem?_eq_getElem (by simp [maskBytes]; omega)] at hm
    exact hm

end

section
variable [Host] {k : Nat} {m0 : MachineData} {F box blk : BitVec 64} {wb : ℕ → BitVec 64}
  {sb : SkipBlock} {block : ℕ → BitVec 64}

/-- **The machine at `b124` is at `T124`**, its variables read off. -/
theorem atCut_T124 (hin : StageIn m0 F box blk wb sb block) {r zs half : Nat} (hr5 : r < 5)
    (hzs : zs < 16) (hh : half < 2) {A : ℕ → ℕ → Ymm} {st : MachineState}
    (h : At124 k m0 F box sb.weights embedR block r zs half A st) (pk : ℕ → ℕ → ℕ → BitVec 64) :
    AtCut slay (T124 r zs half) (Vread st.data.dmem (geoOf F box blk wb) pk) st.data := by
  refine atCut_stdT (geoOk_of hin h.kept.1 h.kept.2.1) h.rsp h.r15 (fun p hp ↦ ?_) fun w hw ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show reg st.data .rsp = (slay.env _ _).base 0 + BitVec.ofInt 64 0
      rw [slay_base0]; simp
    · show reg st.data .r15 = (slay.env _ _).base 1 + BitVec.ofInt 64 0
      rw [slay_base1]; simp
  rcases List.mem_append.mp (List.mem_mergeSort.mp hw) with hw | hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      rw [litW_slot half hh]
      exact lit_bytes h.base (by unfold slotBase; omega)
    · refine ⟨rfl, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := by simp only at hi; omega
      show st.data.dmem.get? (F + 28#64) = _
      rw [h.flag, show ∀ (e : Env) (x : Nat), (Sym.lit x).eval e = BitVec.ofNat 64 x from fun _ _ ↦ rfl]
      split_ifs <;> decide
    · exact ⟨rfl, lit_bytes h.ctr.1 (by omega)⟩
    · exact ⟨rfl, lit_bytes h.ctr.2.1 (by omega)⟩
    · exact ⟨rfl, lit_bytes h.ctr.2.2.1 (by omega)⟩
    · exact ⟨rfl, lit_bytes h.ctr.2.2.2 (by omega)⟩
  · exact frameConst_ok hin h.kept.1 pk hw

/-- **The machine at `b51` is at `T51`**, its variables read off. -/
theorem atCut_T51 (hin : StageIn m0 F box blk wb sb block) (pk : ℕ → ℕ → ℕ → BitVec 64) :
    AtCut slay T51 (Vread m0.dmem (geoOf F box blk wb) pk) m0 := by
  refine atCut_stdT (geoOk_of hin (SKept.refl _ _ _) fun _ h ↦ h) hin.rsp hin.r15 (fun p hp ↦ ?_)
    fun w hw ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show reg m0 .rsp = (slay.env _ _).base 0 + BitVec.ofInt 64 0
      rw [slay_base0]; simp
    · show reg m0 .r15 = (slay.env _ _).base 1 + BitVec.ofInt 64 0
      rw [slay_base1]; simp
    · show reg m0 .r14 = (slay.env _ _).base 0 + BitVec.ofInt 64 3816
      rw [slay_base0, hin.r14, show reg m0 .rsp = F from hin.rsp]
      rfl
  rcases List.mem_append.mp (List.mem_mergeSort.mp hw) with hw | hw
  · cases hw
  · exact frameConst_ok hin (SKept.refl _ _ _) pk hw

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
