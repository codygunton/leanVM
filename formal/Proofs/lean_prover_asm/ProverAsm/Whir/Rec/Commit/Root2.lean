module

public import ProverAsm.Whir.Rec.Commit.Root1
public import ProverAsm.Whir.Rec.Commit.Small
public import ProverAsm.Commit.X64.Keep.Post
import all ProverAsm.Whir.Rec.Commit.Walks3
import ProverAsm.Heavy

/-!
# A level's next commitment: the record

`root_move` (2792 to 2818): the codeword, the encode's tables and the tree move to `2688(%rsp)`, and the span that no subscriber entered is dropped.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The `n` bytes at `p` of `d` are at `p'` of `d'`.** -/
def Moves (d d' : DataMem) (p p' : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

/-- The ghosts at directive 2792: the words that move. -/
def gJ2 (m0 m : MachineData) : Nat → BitVec 64 := fun n ↦
  if n = 17 then rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  else if n < 50 then BitVec.ofNat 64 (wordOf m.dmem (fr m0 (960 + 8 * (n - 40))) 8)
  else if n < 60 then BitVec.ofNat 64 (wordOf m.dmem (fr m0 (1504 + 8 * (n - 50))) 8)
  else if n < 70 then BitVec.ofNat 64 (wordOf m.dmem (fr m0 (288 + 8 * (n - 60))) 8)
  else if n = 70 then BitVec.ofNat 64 (wordOf m.dmem (fr m0 40) 8)
  else BitVec.ofNat 64 (wordOf m.dmem (fr m0 224) 8)

/-- The offsets of these words, and where they go. -/
def movesJ : List (Nat × Nat × Nat) := [(40, 960, 2688), (41, 968, 2696), (42, 976, 2704), (43, 984, 2712), (44, 992, 2720), (45, 1000, 2728), (46, 1008, 2736), (47, 1016, 2744), (48, 1024, 2752),
  (50, 1504, 2760), (51, 1512, 2768), (52, 1520, 2776), (53, 1528, 2784), (54, 1536, 2792), (55, 1544, 2800), (60, 288, 2808), (61, 296, 2816), (62, 304, 2824), (63, 312, 2832), (64, 320, 2840),
  (70, 40, 2848), (71, 224, 2856)]

def limJ2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 2696, 2872), (0, 3144, 3184)]

end

public section

section
variable {d d' : DataMem} {p p' q : BitVec 64} {n o : Nat}

theorem Moves.sub (h : Moves d d' p p' n) {k : Nat} (hk : o + k ≤ n) : Moves d d' (off p o) (off p' o) k := fun i hi ↦ by
  have := h (o + i) (by omega)
  unfold off
  rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Moves.mono (h : Moves d d' p p' n) {k : Nat} (hk : k ≤ n) : Moves d d' p p' k := fun i hi ↦ h i (by omega)

theorem Moves.usize {v : Nat} (h : Moves d d' p p' 8) (hv : UsizeAt d p v) : UsizeAt d' p' v := ⟨hv.1, fun i hi ↦ (h i hi).trans (hv.2 i hi)⟩

theorem Moves.usizeOff {v : Nat} (h : Moves d d' p p' n) (hk : o + 8 ≤ n) (hv : UsizeAt d (off p o) v) : UsizeAt d' (off p' o) v := (h.sub hk).usize hv

theorem Moves.word (h : Moves d d' p p' 8) : wordOf d' p' 8 = wordOf d p 8 := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (List.mem_range.mp hi)]

theorem Moves.vec {len : Nat} (h : Moves d d' p p' 24) (hv : VecAt d p q len) : VecAt d' p' q len := by
  obtain ⟨cap, h0, h1, h2, h3⟩ := hv
  exact ⟨cap, (h.mono (by decide)).usize h0, h.usizeOff (by decide) h1, h.usizeOff (by decide) h2, h3⟩

theorem Moves.codewordBuf (h : Moves d d' p p' 72) : CodewordBuf d' p' = CodewordBuf d p := by
  unfold CodewordBuf
  rw [(h.mono (k := 8) (by decide)).word, (h.sub (o := 56) (k := 8) (by decide)).word, (h.sub (o := 64) (k := 8) (by decide)).word]

/-- **A codeword record that moved.** Its buffer has the same bytes. -/
theorem Moves.codeword {N s w : Nat} {lane : Nat → Array K} {msg : List K} (h : Moves d d' p p' 72) (ht : wordOf d p 8 < 2) (hb : ∀ x ∈ CodewordBuf d p, Eqs d d' x.1 x.2) (hc : CodewordAt d p N s w lane msg) :
    CodewordAt d' p' N s w lane msg := by
  obtain ⟨h1, h2, h3, deep, maxG, h4, h5, h6, h7, h8⟩ := hc
  have u : ∀ {o v : Nat}, o + 8 ≤ 72 → UsizeAt d (off p o) v → UsizeAt d' (off p' o) v := fun hk hv ↦ h.usizeOff hk hv
  have hv : ∀ {w : BitVec 64} {xs : List K}, VecKAt d (off p 48) w xs → VecKAt d' (off p' 48) w xs := fun {w xs} ⟨k1, k2⟩ ↦ by
    refine ⟨(h.sub (o := 48) (k := 24) (by decide)).vec k1, Eqs.ks (hb (w, 8 * xs.length) ?_) k2⟩
    obtain ⟨cap, -, e1, e2, -⟩ := k1
    have f1 := usize_word e1
    have f2 := usize_word e2
    have e : ∀ a b, off (off p a) b = off p (a + b) := fun a b ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at f1 f2
    unfold CodewordBuf
    rw [ite_eq_right (by omega), f1, f2]
    simp
  refine ⟨u (by decide) h1, u (by decide) h2, u (by decide) h3, deep, maxG, u (by decide) h4, u (by decide) h5, h6, h7, ?_⟩
  rcases h8 with ⟨h8, w, h9⟩ | ⟨h8, w, xs, h9, h10⟩ | ⟨h8, -⟩
  · exact .inl ⟨(h.mono (by decide)).usize h8, w, hv h9⟩
  · exact .inr (.inl ⟨(h.mono (by decide)).usize h8, w, xs, hv h9, h10⟩)
  · exact absurd (usize_word h8) (by omega)

end

/-- Two words with one value have the same bytes. -/
theorem moves_word [Kraken.Labels] {m m' : MachineData} {p p' : BitVec 64} {v : Nat} (h : WordAt m.dmem p 8 v) (h' : WordAt m'.dmem p' 8 v) : Moves m.dmem m'.dmem p p' 8 := fun i hi ↦ by
  have e : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.2 ▸ wordOf_lt m.dmem p)]
  rw [known_word (d := m') (v := BitVec.ofNat 64 v) (by rw [e]; exact h') hi, known_word (d := m) (v := BitVec.ofNat 64 v) (by rw [e]; exact h) hi]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kd : Nat} {st s0 : MachineState}

/-- **From 2792 to 2818.** -/
theorem root_move (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hpd : Placed spanCode kd) (hS : 40 + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2792)) (hr : Reaches s0 st) (r15 : reg st.data .r15 = fr m0 3136)
    (w784 : FrWord m0 784 0 st.data) (w752 : FrWord m0 752 2 st.data) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own recFrame σ' lines' own (frOf limJ2) st'.data → st'.pc = Host.addrOf (k + 2818) → reg st'.data .r15 = fr m0 3136 →
      Moves st.data.dmem st'.data.dmem (fr m0 960) (fr m0 2688) 72 → Moves st.data.dmem st'.data.dmem (fr m0 1504) (fr m0 2760) 48 → Moves st.data.dmem st'.data.dmem (fr m0 288) (fr m0 2808) 40 →
      Moves st.data.dmem st'.data.dmem (fr m0 40) (fr m0 2848) 8 → Moves st.data.dmem st'.data.dmem (fr m0 224) (fr m0 2856) 8 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS8 : recFrame + 8 ≤ S := by omega
  have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat st.data := fun {o} ho ↦ word_self fun i hi ↦ by
    have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + i) (by omega)
    have := hk.stk_map H (hsl.2.2 (by omega))
    rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hg : ∀ x ∈ movesJ, gJ2 m0 st.data x.1 = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.1) 8) ∧ x.2.1 + 8 ≤ recFrame := by
    simp only [movesJ, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals first | rfl | decide
  have hm : ∀ x ∈ movesJ, FrWord m0 x.2.1 (gJ2 m0 st.data x.1).toNat st.data := fun x hx ↦ by rw [(hg x hx).1]; exact hself (hg x hx).2
  refine walk0 (g := gJ2 m0 st.data) H hAr hS8 hp hk wJ2 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atJ2, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨3136, rfl, r15⟩)
  · have hw : atJ2.words = [fw 784 (.lit 0), fw 752 (.lit 2)] ++ movesJ.map fun x ↦ fw x.2.1 (.var x.1) := by decide +kernel
    intro w hw'
    rw [hw] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨rfl, rfl, by decide, w784⟩
      · exact ⟨rfl, rfl, by decide, w752⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
      exact ⟨rfl, rfl, Nat.le_add_left _ _, hm x hx⟩
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS8 hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limJ2) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! spanL ∧ retOf st1.data = Host.addrOf (k + 2818) := hl.2.2
  have hk1 := hM1.kept
  have hmv : ∀ x ∈ movesJ, FrWord m0 x.2.2 (gJ2 m0 st.data x.1).toNat st1.data := fun x hx ↦ by
    have h : (movesJ.all fun x ↦ hasWord atJ2 wJ2.S0 0 (x.2.2 + 8) (.var x.1)) = true := by decide +kernel
    exact frw (List.all_eq_true.mp h x hx)
  have w3136 := frw (o := 3136) (v := .lit 2) (by decide +kernel)
  have g1 : reg st1.data .rdi = fr m0 3136 := rp .rdi rfl
  have hst : StackOk st1.data 40 := (hk1.rtPre H (by omega) hS).1
  obtain ⟨n1, n2⟩ := frame_nat H hk1 hS8 (o := 3136) (by decide)
  have hrs := H.rsp
  have hsub : (rspOf st1.data - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - (recFrame + 8) - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), n2]
  have h31 : 3136 + 8 + 48 ≤ recFrame := by decide
  have hsp := span_spec hpd hst (by rw [g1]; exact w3136) (by rw [g1]; unfold NoWrap; omega) (by rw [g1]; unfold Apart; omega)
  rw [show (⟨st1.data, Kraken.label! spanL⟩ : MachineState) = st1 from by rw [← hpc1.1]] at hsp
  refine (eventually_reaches hsp).bind fun st2 ⟨hq, hr2⟩ ↦ ?_
  have hM2 := (Mid.start hk1).quiet H hAr hS hq
  have mv : ∀ x ∈ movesJ, Moves st.data.dmem st2.data.dmem (fr m0 x.2.1) (fr m0 x.2.2) 8 := fun x hx ↦ by
    have hb : ∀ x ∈ movesJ, x.2.2 + 8 ≤ frN := by decide
    exact moves_word (hm x hx) (hM2.word (hmv x hx) rfl (hb x hx))
  have join : ∀ {a b n : Nat}, (∀ j < n, Moves st.data.dmem st2.data.dmem (fr m0 (a + 8 * j)) (fr m0 (b + 8 * j)) 8) → Moves st.data.dmem st2.data.dmem (fr m0 a) (fr m0 b) (8 * n) := fun {a b n} h i hi ↦ by
    have h1 := h (i / 8) (by omega) (i % 8) (by omega)
    rw [fr_off, fr_off] at h1
    unfold off at h1
    rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h1
  refine cont st2 (by simpa only [List.append_nil] using hM1.trans hM2) (hq.pc.trans hpc1.2) ((hq.saved.1 _ rfl).trans (rp .r15 rfl)) (join (n := 9) fun j hj ↦ ?_) (join (n := 6) fun j hj ↦ ?_) (join (n := 5) fun j hj ↦ ?_)
    (mv (70, 40, 2848) (by decide)) (mv (71, 224, 2856) (by decide)) (hr1.trans hr2)
  · have h : ∀ j < 9, (40 + j, 960 + 8 * j, 2688 + 8 * j) ∈ movesJ := by decide
    have := mv (40 + j, 960 + 8 * j, 2688 + 8 * j) (h j hj)
    simpa only using this
  · have h : ∀ j < 6, (50 + j, 1504 + 8 * j, 2760 + 8 * j) ∈ movesJ := by decide
    have := mv (50 + j, 1504 + 8 * j, 2760 + 8 * j) (h j hj)
    simpa only using this
  · have h : ∀ j < 5, (60 + j, 288 + 8 * j, 2808 + 8 * j) ∈ movesJ := by decide
    have := mv (60 + j, 288 + 8 * j, 2808 + 8 * j) (h j hj)
    simpa only using this

end

end

end ProverAsm.Whir.Rec.Commit
