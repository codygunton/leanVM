module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Contents
import ProverAsm.Heavy

/-!
# The staging's ways between the `run_group`s (x86-64)

- **`fresh_ok`**: from a template at `b51` or `b124` to the next slice group's prologue at `b90`: the way to the first body's loads (`headB`), the 20 bodies (`bodies_ok`), the way from the last body with the row's weights (`lastB`).
- **`mid_ok`**: from `b124` after group `0` back to `b90` for group `1` (`midB`).
- **`end_ok`**: from `b124` after the last group to `b127` (`endB`).

The checks are decided for each slice group in `Decide/`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1 ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-! ## The templates that the walks read -/

/-- The constants of the frame at `b124`. -/
def lits124 (r zs half : Nat) : List Write :=
  [⟨0, 8, 8, litW (64 * (half : Int) - 16)⟩, ⟨0, 28, 1, .lit (if half = 0 then 1 else 0)⟩, ⟨0, 496, 8, .lit (r + 1)⟩, ⟨0, 504, 8, .lit (320 * r)⟩, ⟨0, 512, 8, .lit (4 * zs + 4)⟩,
    ⟨0, 520, 8, .lit (15 - zs)⟩]

/-- What the ways from `b124` read. -/
def N124 (r zs half : Nat) : CutT := ⟨baseR, lits124 r zs half ++ ⟨0, 528, 8, .ptr 5 0⟩ :: maskC, []⟩

/-- What the way from `b51` reads. -/
def N51 : CutT := ⟨baseR ++ [(.r14, .ptr 0 3816)], ⟨0, 528, 8, .ptr 5 0⟩ :: maskC, []⟩

/-- `run_group`'s registers at its prologue, for group `half`. -/
def endR (half : Nat) (rax : Sym) : List (Reg64 × Sym) := [(.r14, .label jt0), (.r10, .lit half), (.rax, rax)]

/-! ## The checks -/

/-- **From `i` to the loads of the first body of `(r, zs)`.** -/
def headB (N : CutT) (i r zs : Nat) : Bool := walkB jtB [402] N i (bodyT r zs 0 0 (embPos r zs 0)) 402 wrH [] (loadB (embPos r zs 0))

/-- The way to the slice group after `(r, zs)`, if there is one. -/
def nextHeadB (r zs : Nat) : Bool :=
  match nextGroup r zs with
  | some (r', zs') => headB (N124 r zs 1) 2012 r' zs'
  | none => true

/-- **From the last body of `(r, zs)` to `run_group`**, with the row's weights. RAX's low byte is the group flag. -/
def lastB (r zs : Nat) : Bool :=
  walkB jtB [701] ⟨(bodyT r zs 4 4 (embPos r zs 19)).regs, bodyW r zs 4 ++ (hdrL ++ rowW r zs), []⟩ 575
    ⟨baseR ++ endR 0 (.bin .merge .W8 (.ptr 2 0) (.lit 1)), litW90 r zs 0 ++ stackW true r zs, []⟩ 701 wrL [] fun _ ↦ true

/-- **From group `0` to group `1`** of `(r, zs)`. -/
def midB (r zs : Nat) : Bool := walkB jtB [701] (N124 r zs 0) 2012 ⟨baseR ++ endR 1 (.lit 0), litW90 r zs 1, []⟩ 701 [(0, 8, 8)] [] fun _ ↦ true

/-- **From the last group to `b127`.** -/
def endB : Bool := walkB jtB [2028] (N124 4 15 1) 2012 ⟨baseR, [], []⟩ 2028 [(0, 8, 8)] [] fun _ ↦ true

/-- **All checks of the embedding loop.** -/
structure BodiesOk : Prop where
  embed : EmbedOk
  store : ∀ x < 5, ∀ s < 4, storeB x s = true
  next : ∀ r < 5, ∀ zs < 16, ∀ k < 19, nextB r zs k = true
  last : ∀ r < 5, ∀ zs < 16, lastB r zs = true

/-- The packs of slice group `(r, zs)` are `avx2::embed`'s on the block. -/
def PacksV (V : ℕ → BitVec 64) (block : ℕ → BitVec 64) (r zs : ℕ) : Prop :=
  ∀ x < 5, ∀ s < 4, ∀ q < 32, V (packVar x q s) = (embedR (words block (embPos r zs (4 * x + s))) q).setWidth 64

/-- The packs of the bodies `0` to `k`. -/
def packsK : ℕ → List Write
  | 0 => embWords 0 0
  | k + 1 => embWords ((k + 1) / 4) ((k + 1) % 4) ++ packsK k

/-- What the staging of a slice group carries from the template `T`. -/
def freshW (T : CutT) (r zs : ℕ) : List Write := keepW T ++ (hdrW T ++ (accW ++ rowW r zs))

end

public section

theorem b51_eq : b51Offset = 341 := by decide +kernel
theorem b90_eq : b90Offset = 701 := by decide +kernel
theorem b124_eq : b124Offset = 2012 := by decide +kernel
theorem b127_eq : b127Offset = 2028 := by decide +kernel

/-! ## The packs -/

theorem mem_packsK {k : ℕ} : ∀ {i : ℕ}, i ≤ k → ∀ w ∈ embWords (i / 4) (i % 4), w ∈ packsK k := by
  induction k with
  | zero =>
    intro i hi w hw
    obtain rfl : i = 0 := by omega
    exact hw
  | succ k ih =>
    intro i hi w hw
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact List.mem_append_right _ (ih (by omega) w hw)
    · obtain rfl : i = k + 1 := by omega
      exact List.mem_append_left _ hw

theorem of_packsK {k : ℕ} : ∀ {w : Write}, w ∈ packsK k → ∃ i ≤ k, ∃ q < 32, w = ⟨1, packOff (i / 4) q (i % 4), 8, .var (packVar (i / 4) q (i % 4))⟩ := by
  induction k with
  | zero =>
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact ⟨0, Nat.le_refl _, q, List.mem_range.mp hq, rfl⟩
  | succ k ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      exact ⟨k + 1, Nat.le_refl _, q, List.mem_range.mp hq, rfl⟩
    · obtain ⟨i, hi, h⟩ := ih hw
      exact ⟨i, by omega, h⟩

/-- The packs are carried by a walk that writes in the frame only. -/
theorem packsK_frame {k : ℕ} (hk : k < 20) {wr : List (ℕ × ℕ × ℕ)} (h0 : ∀ t ∈ wr, t.1 = 0) : ∀ w ∈ packsK k, lowB w.v = true ∧ carryB wr w = true := by
  intro w hw
  obtain ⟨i, hi, q, hq, rfl⟩ := of_packsK hw
  have hlow : lowB (.var (packVar (i / 4) q (i % 4))) = true := decide_eq_true (by unfold packVar; omega)
  refine ⟨hlow, carryB_key hlow ?_⟩
  simp only [carryB, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, List.all_eq_true.mpr fun t ht ↦ by simp [h0 t ht]⟩
  show decide (packOff (i / 4) q (i % 4) + 8 ≤ 30112) = true
  exact decide_eq_true (by unfold packOff; omega)

/-- The packs of the bodies before are apart from a body's. -/
theorem packsK_store {k : ℕ} (hk : k < 19) : ∀ w ∈ packsK k, carryB (wrS ((k + 1) / 4) ((k + 1) % 4)) w = true := by
  intro w hw
  obtain ⟨i, hi, q, hq, rfl⟩ := of_packsK hw
  have hlow : lowB (.var (packVar (i / 4) q (i % 4))) = true := decide_eq_true (by unfold packVar; omega)
  refine carryB_key hlow ?_
  simp only [carryB, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, List.all_eq_true.mpr fun t ht ↦ ?_⟩
  · show decide (packOff (i / 4) q (i % 4) + 8 ≤ 30112) = true
    exact decide_eq_true (by unfold packOff; omega)
  · rcases List.mem_append.mp (show t ∈ wrF ++ (List.range 32).map fun q ↦ (1, packOff ((k + 1) / 4) q ((k + 1) % 4), 8) from ht) with ht | ht
    · simp [(show ∀ t ∈ wrF, t.1 = 0 by decide) t ht]
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hq'
      have h : packOff (i / 4) q (i % 4) + 8 ≤ packOff ((k + 1) / 4) q' ((k + 1) % 4) ∨ packOff ((k + 1) / 4) q' ((k + 1) % 4) + 8 ≤ packOff (i / 4) q (i % 4) := by
        unfold packOff
        omega
      rcases h with h | h <;> simp [h]

/-! ## The bodies -/

section
variable [Host] {C : Conf} {V : ℕ → BitVec 64} {k0 : ℕ}

/-- **The 20 bodies of slice group `(r, zs)`**, from the first one's loads. -/
theorem bodies_ok (hp : Placed code k0) (hc : BodiesOk) {r zs : ℕ} (hr : r < 5) (hzs : zs < 16) {block : ℕ → BitVec 64} (hV : PacksV V block r zs) {W : List Write} (hW : ∀ w ∈ W, Carried w)
    {st1 : MachineState} (hpc : st1.pc = Host.addrOf (k0 + 402)) (hB : BlockAt V block st1.data) (hA : AtCut slay ⟨(bodyT r zs 0 0 (embPos r zs 0)).regs ++ [], bodyW r zs 0 ++ W, []⟩ V st1.data)
    (hvec : ∀ q ∈ embedT.vregs, VecOk (slay.env st1.data (bodyV V (words block (embPos r zs 0)))) q.2 (st1.data.zmms.get512 q.1)) (hC : RgIn C.Rd C.Wr slay V st1.data) :
    ∀ k < 20, Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k0 + 575) ∧
      AtCut slay ⟨(bodyT r zs (k / 4) (k % 4 + 1) (embPos r zs k)).regs, bodyW r zs (k / 4) ++ (packsK k ++ W), []⟩ V st'.data ∧ Keeps slay V st1.data st'.data) st1 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact fill_ok hp (by decide) (by decide) hc.embed (hc.store 0 (by decide) 0 (by decide)) (fun w hw ↦ ⟨(hW w hw).1, (hW w hw).store (by decide) (by decide)⟩)
      (fun q hq ↦ hV 0 (by decide) 0 (by decide) q hq) hpc hA hvec hC
  | succ k ih =>
    intro hk
    refine (ih (by omega)).bindR fun st2 ⟨hpc2, hA2, hK2⟩ ↦ ?_
    refine (body_ok hp hr hzs (by omega) (hc.next r hr zs hzs k (by omega)) hc.embed (hc.store _ (by omega) _ (by omega)) (W := packsK k ++ W) (fun w hw ↦ ?_) (fun q hq ↦ ?_) hpc2 (hB.keep hK2) hA2 (hC.keeps hK2)).monoR
      fun st3 ⟨h1, h2, h3⟩ ↦ ⟨h1, AtCut.sub h2 (AtCut.regs_all h2 fun q hq ↦ (bodyT_regs _ _ _ _ _ q hq).1) (fun w hw ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil), hK2.trans h3⟩
    · rcases List.mem_append.mp hw with hw | hw
      · have h := packsK_frame (by omega) (wr := wrN) (by decide) w hw
        exact ⟨h.1, h.2, packsK_store (by omega) w hw⟩
      · exact ⟨(hW w hw).1, (hW w hw).next, (hW w hw).store (by omega) (by omega)⟩
    · have h := hV ((k + 1) / 4) (by omega) ((k + 1) % 4) (by omega) q hq
      rwa [show 4 * ((k + 1) / 4) + (k + 1) % 4 = k + 1 by omega] at h
    · simp only [packsK, List.append_assoc] at hw
      exact hw

/-! ## The ways -/

/-- **From a template to the next slice group's prologue.** -/
theorem fresh_ok (hp : Placed code k0) (hc : BodiesOk) {T N : CutT} {i r zs : ℕ} (hr : r < 5) (hzs : zs < 16) (hhead : headB N i r zs = true) (hstart : StartOk T) (hdr : ∀ w ∈ hdrL, w ∈ hdrW T)
    (hNw : ∀ w ∈ N.words, w ∈ T.words) (hNr : ∀ p ∈ N.regs, T.regs.lookup p.1 = some p.2) (hNv : N.vregs = []) (hW : ∀ w ∈ freshW T r zs, w ∈ T.words ∧ Carried w)
    {block : ℕ → BitVec 64} (hV : PacksV V block r zs) {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + i)) (hB : BlockAt V block st.data) (hA : AtCut slay T V st.data) (hC : RgIn C.Rd C.Wr slay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k0 + b90Offset) ∧ ∃ Te, End90 T Te r zs 0 ∧ AtCut slay Te V st'.data ∧ Keeps slay V st.data st'.data) st := by
  have hN : AtCut slay N V st.data := AtCut.sub hA (fun p hp ↦ hA.reg (hNr p hp)) hNw fun p hp ↦ by rw [hNv] at hp; exact absurd hp List.not_mem_nil
  refine (carry_ok hp hhead hpc hN hC (W := freshW T r zs) (R := []) (AtCut.bytes hA (fun w hw ↦ (hW w hw).1) fun w hw ↦ (hW w hw).2.head) fun p hp ↦ absurd hp List.not_mem_nil).bindR
    fun st1 ⟨hpc1, ⟨lf1, _, hP1, hm1⟩, hA1, hK1⟩ ↦ ?_
  refine (bodies_ok hp hc hr hzs hV (fun w hw ↦ (hW w hw).2) hpc1 (hB.keep hK1) hA1 (loads_ok (by unfold embPos; omega) hB hm1 hP1) (hC.keeps hK1) 19 (by decide)).bindR fun st2 ⟨hpc2, hA2, hK2⟩ ↦ ?_
  have hR2 := AtCut.regs_all hA2 fun q hq ↦ (bodyT_regs _ _ _ _ _ q hq).1
  have hsub : ∀ w ∈ bodyW r zs 4 ++ (hdrL ++ rowW r zs), w ∈ bodyW r zs (19 / 4) ++ (packsK 19 ++ freshW T r zs) := fun w hw ↦ by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ h
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ (List.mem_append_left _ (hdr w h))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))
  have hN2 : AtCut slay ⟨(bodyT r zs 4 4 (embPos r zs 19)).regs, bodyW r zs 4 ++ (hdrL ++ rowW r zs), []⟩ V st2.data := AtCut.sub hA2 hR2 hsub fun q hq ↦ absurd hq List.not_mem_nil
  refine (carry_ok hp (hc.last r hr zs hzs) hpc2 hN2 ((hC.keeps hK1).keeps hK2) (W := packsK 19 ++ freshW T r zs) (R := []) (AtCut.bytes hA2 (fun w hw ↦ List.mem_append_right _ hw) fun w hw ↦
    (List.mem_append.mp hw).elim (fun h ↦ (packsK_frame (by decide) (by decide) w h).2) fun h ↦ (hW w h).2.last) fun p hp ↦ absurd hp List.not_mem_nil).monoR
    fun st3 ⟨hpc3, _, hA3, hK3⟩ ↦ ⟨by rw [b90_eq]; exact hpc3, _, ⟨hstart, rfl, rfl, rfl, fun w hw ↦ ?_⟩, hA3, hK1.trans (hK2.trans hK3)⟩
  have hw := List.mem_mergeSort.mp hw
  simp only [List.mem_append] at hw
  rcases hw with ((((hw | hw) | hw) | hw) | hw) | hw
  · exact List.mem_append_left _ (List.mem_append_left _ hw)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))))
  · refine List.mem_append_right _ (List.mem_append_left _ ?_)
    simp only [packW, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨x, hx, q, hq, s, hs, rfl⟩ := hw
    refine mem_packsK (i := 4 * x + s) (by omega) _ ?_
    rw [show (4 * x + s) / 4 = x by omega, show (4 * x + s) % 4 = s by omega]
    exact List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_right _ hw)

/-- What the ways from `b124` that stage nothing carry from the template `T`. -/
@[expose] def oldW (T : CutT) (r zs : ℕ) : List Write := keepW T ++ (hdrW T ++ (accW ++ (packW false ++ stackW false r zs)))

/-- **From `b124` after group `0` to the prologue of group `1`.** -/
theorem mid_ok (hp : Placed code k0) {T : CutT} {r zs : ℕ} (hmid : midB r zs = true) (hstart : StartOk T) (hNw : ∀ w ∈ (N124 r zs 0).words, w ∈ T.words) (hNr : ∀ p ∈ baseR, T.regs.lookup p.1 = some p.2)
    (hW : ∀ w ∈ oldW T r zs, w ∈ T.words ∧ carryB [(0, 8, 8)] w = true) {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + b124Offset)) (hA : AtCut slay T V st.data) (hC : RgIn C.Rd C.Wr slay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k0 + b90Offset) ∧ ∃ Te, End90 T Te r zs 1 ∧ AtCut slay Te V st'.data ∧ Keeps slay V st.data st'.data) st := by
  have hN : AtCut slay (N124 r zs 0) V st.data := AtCut.sub hA (fun p hp ↦ hA.reg (hNr p hp)) hNw fun p hp ↦ absurd hp List.not_mem_nil
  rw [b124_eq] at hpc
  refine (carry_ok hp hmid hpc hN hC (W := oldW T r zs) (R := []) (AtCut.bytes hA (fun w hw ↦ (hW w hw).1) fun w hw ↦ (hW w hw).2) fun p hp ↦ absurd hp List.not_mem_nil).monoR
    fun st1 ⟨hpc1, _, hA1, hK1⟩ ↦ ⟨by rw [b90_eq]; exact hpc1, _, ⟨hstart, rfl, rfl, rfl, fun w hw ↦ ?_⟩, hA1, hK1⟩
  have hw := List.mem_mergeSort.mp hw
  simp only [List.mem_append] at hw
  rcases hw with ((((hw | hw) | hw) | hw) | hw) | hw
  · exact List.mem_append_left _ hw
  · exact List.mem_append_right _ (List.mem_append_left _ hw)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hw))))

/-- **From `b124` after the last group to `b127`.** -/
theorem end_ok (hp : Placed code k0) {T : CutT} (hend : endB = true) (hstart : StartOk T) (hNw : ∀ w ∈ (N124 4 15 1).words, w ∈ T.words) (hNr : ∀ p ∈ baseR, T.regs.lookup p.1 = some p.2)
    (hW : ∀ w ∈ oldW T 4 15, w ∈ T.words ∧ carryB [(0, 8, 8)] w = true) {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + b124Offset)) (hA : AtCut slay T V st.data) (hC : RgIn C.Rd C.Wr slay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k0 + b127Offset) ∧ ∃ Te, End127 T Te ∧ AtCut slay Te V st'.data ∧ Keeps slay V st.data st'.data) st := by
  have hN : AtCut slay (N124 4 15 1) V st.data := AtCut.sub hA (fun p hp ↦ hA.reg (hNr p hp)) hNw fun p hp ↦ absurd hp List.not_mem_nil
  rw [b124_eq] at hpc
  refine (carry_ok hp hend hpc hN hC (W := oldW T 4 15) (R := []) (AtCut.bytes hA (fun w hw ↦ (hW w hw).1) fun w hw ↦ (hW w hw).2) fun p hp ↦ absurd hp List.not_mem_nil).monoR
    fun st1 ⟨hpc1, _, hA1, hK1⟩ ↦ ⟨by rw [b127_eq]; exact hpc1, _, ⟨hstart, fun w hw ↦ ?_⟩, hA1, hK1⟩
  have hw := List.mem_mergeSort.mp hw
  simp only [List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · exact List.mem_append_right _ (List.mem_append_left _ hw)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))

end

/-! ## The templates at `b51` and `b124` -/

section
variable {regs : List (Reg64 × Sym)} {lits : List Write}

theorem freshW_std (hl : ∀ w ∈ lits, LitOk w) {r zs : ℕ} (hr : r < 5) (hzs : zs < 16) : ∀ w ∈ freshW (stdT regs lits) r zs, w ∈ (stdT regs lits).words ∧ Carried w := fun w hw ↦ by
  rcases List.mem_append.mp hw with h | h
  · exact keepW_carried hl w h
  rcases List.mem_append.mp h with h | h
  · exact hdrW_carried hl w h
  rcases List.mem_append.mp h with h | h
  · exact accW_carried w h
  · exact rowW_carried hr hzs w h

theorem oldW_std (hl : ∀ w ∈ lits, LitOk w) {r zs : ℕ} : ∀ w ∈ oldW (stdT regs lits) r zs, w ∈ (stdT regs lits).words ∧ carryB [(0, 8, 8)] w = true := fun w hw ↦ by
  have hc : ∀ {w : Write}, w ∈ (stdT regs lits).words ∧ Carried w → w ∈ (stdT regs lits).words ∧ carryB [(0, 8, 8)] w = true := fun h ↦
    ⟨h.1, carry_sub (fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact List.mem_cons_self) h.2.last⟩
  rcases List.mem_append.mp hw with h | h
  · exact hc (keepW_carried hl w h)
  rcases List.mem_append.mp h with h | h
  · exact hc (hdrW_carried hl w h)
  rcases List.mem_append.mp h with h | h
  · exact hc (accW_carried w h)
  rcases List.mem_append.mp h with h | h
  · have h' := packW_old (regs := regs) (lits := lits) w h
    exact ⟨h'.1, h'.2.2⟩
  · have h' := stackW_old (regs := regs) hl w h
    exact ⟨h'.1, h'.2.2⟩

theorem lits124_ok {r zs half : ℕ} (hh : half < 2) : ∀ w ∈ lits124 r zs half, LitOk w := by
  intro w hw
  simp only [lits124, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_, .inl (by simp)⟩
    interval_cases half <;> decide
  · exact ⟨rfl, rfl, .inr (.inl (by simp))⟩
  all_goals exact ⟨rfl, rfl, .inr (.inr (by simp))⟩

/-- What the ways from `b124` read is in the template there. -/
theorem N124_sub {r zs half : ℕ} : ∀ w ∈ (N124 r zs half).words, w ∈ (T124 r zs half).words := fun w hw ↦ by
  rcases List.mem_append.mp hw with h | h
  · exact mem_lits (.inl h)
  rcases List.mem_cons.mp h with rfl | h
  · exact mem_lits (.inr List.mem_cons_self)
  rcases List.mem_append.mp h with h | h
  · exact mem_lits (.inr (List.mem_cons_of_mem _ h))
  · exact mem_const h

theorem N51_sub : ∀ w ∈ N51.words, w ∈ T51.words := fun w hw ↦ by
  rcases List.mem_cons.mp hw with rfl | h
  · exact mem_lits (.inr List.mem_cons_self)
  rcases List.mem_append.mp h with h | h
  · exact mem_lits (.inr (List.mem_cons_of_mem _ h))
  · exact mem_const h

theorem baseR_124 {r zs half : ℕ} : ∀ p ∈ baseR, (T124 r zs half).regs.lookup p.1 = some p.2 := fun p hp ↦ by
  simp only [baseR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

theorem regs_51 : ∀ p ∈ N51.regs, T51.regs.lookup p.1 = some p.2 := fun p hp ↦ by
  simp only [N51, baseR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

end

end

#guard_axioms fresh_ok
#guard_axioms mid_ok
#guard_axioms end_ok

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
