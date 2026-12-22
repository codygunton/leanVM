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
    {block : ℕ → BitVec 64} {T Te : CutT} {r zs half : Nat} (hh : half < 2)
    {V : Nat → BitVec 64} {st st' : MachineState} (hend : End90 T Te r zs half)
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

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
