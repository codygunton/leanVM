module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvKit
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvRead

/-!
# The merge's events in `segments::run` (x86-64): a cell's store

The code stores a word to a cell from the frame's 24 bytes at `o` (`448` or `528`), and its state (`Written`), unless
that is `Written` already:

- `storeMem`: the writes; `store_cell`: the cell they leave;
- `EvM.store`: from the cell's cut to a cut without a window, the objects at the memory with the cell stored
  (`stored`), the model's equation as it was; what the store keeps (`Stored`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event)
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells stateCode)
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- **A store's writes** to the cell's window (region `14`), its word from the frame's offset `o`; `b`: the state's byte
is written too. -/
def storeMem (o : Nat) (b : Bool) : List Write :=
  (if b then [⟨14, 28, 1, .lit 2⟩] else []) ++
    [⟨14, 8, 8, .load 0 (o + 16) 8⟩, ⟨14, 0, 8, .load 0 (o + 8) 8⟩, ⟨14, 16, 8, .load 0 (o + 24) 8⟩]

/-- The cell a store of `w` leaves. -/
def storedCell (x : Cell) (w : E) : Cell := { x with word := w, state := .written }

/-- **What a store to the cell at `b` keeps**: memory off its 32 bytes. -/
def Stored (b : BitVec 64) (d d' : DataMem) : Prop := ∀ q, ¬ InRange b 32 q → d'.get? q = d.get? q

end

public section

section
variable [Kraken.Labels] {E0 : Env} {S : SState} {md : MachineData}

/-- The bytes a store writes: the word's 24 and the state's. -/
theorem store_off (hm : Match E0 S md) (hwf : E0.WFRo) {a : BitVec 64} (h14 : E0.regions[14]? = some (a, 32))
    (hnw : NoWrap a 32) {o : Nat} {b : Bool} (hmem : S.mem = storeMem o b) :
    ∀ k < 32, (24 ≤ k ∧ (k ≠ 28 ∨ b = false)) →
      md.dmem.get? (a + BitVec.ofNat 64 k) = E0.mem0.get? (a + BitVec.ofNat 64 k) := fun k hk hko ↦ by
  have hw : writesWithin S (if b then [(14, 0, 24), (14, 28, 29)] else [(14, 0, 24)]) = true := by
    unfold writesWithin
    rw [hmem]
    cases b <;> rfl
  refine hm.sameOutside_within hwf hw _ fun ⟨q, hq, a', sz, ha, h1, h2⟩ ↦ ?_
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hq0 : q = (14, 0, 24) ∨ (b = true ∧ q = (14, 28, 29)) := by
    cases b
    · exact .inl (List.mem_singleton.mp hq)
    · rcases List.mem_cons.mp hq with h | h
      · exact .inl h
      · exact .inr ⟨rfl, List.mem_singleton.mp h⟩
  rcases hq0 with rfl | ⟨hb, rfl⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (h14.symm.trans ha))
    dsimp only at h1 h2
    omega
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (h14.symm.trans ha))
    dsimp only at h1 h2
    have := hko.2.resolve_right (by rw [hb]; decide)
    omega

/-- **A store changes the cell's bytes only.** -/
theorem store_stored (hm : Match E0 S md) (hwf : E0.WFRo) {a : BitVec 64} (h14 : E0.regions[14]? = some (a, 32))
    (hnw : NoWrap a 32) {o : Nat} {b : Bool} (hmem : S.mem = storeMem o b) : Stored a E0.mem0 md.dmem := fun q hq ↦ by
  have hw : writesWithin S [(14, 0, 32)] = true := by
    unfold writesWithin
    rw [hmem]
    cases b <;> rfl
  refine hm.sameOutside_within hwf hw _ fun ⟨p, hp, a', sz, ha, h1, h2⟩ ↦ hq ?_
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (h14.symm.trans ha))
  dsimp only at h1 h2
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- **The cell after a store** of `w`: its word, `Written`, its count as it was. -/
theorem store_cell (hm : Match E0 S md) (hwf : E0.WFRo) {a R : BitVec 64} (h0 : E0.regions[0]? = some (R - 8#64, 2456))
    (h14 : E0.regions[14]? = some (a, 32)) (hnw : NoWrap a 32) {o : Nat} {b : Bool} (hmem : S.mem = storeMem o b)
    (hws : writesWords (storeMem o b) (wsOf (storeMem o b)) = true) {w : E}
    (hw : WordE E0.mem0 (R + BitVec.ofNat 64 o) w) {x : Cell} (hx : CellAt E0.mem0 a x)
    (hb : b = false → x.state = .written) : CellAt md.dmem a (storedCell x w) := by
  obtain ⟨w0, w1, w2⟩ := hw
  rw [← hmem] at hws
  have hbase : E0.base 0 = R - 8#64 := Env.base_eq h0
  have eR : ∀ i, R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = R - 8#64 + BitVec.ofNat 64 (o + i + 8) := fun i ↦ by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl]
    abel
  have one : ∀ {k i : Nat} {L : UInt64}, k + 8 ≤ 32 →
      (⟨14, k, 8, .load 0 (o + i + 8) 8⟩ : Write) ∈ storeMem o b →
      WordAt E0.mem0 (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) 8 L.toNat →
      WordAt md.dmem (a + BitVec.ofNat 64 k) 8 L.toNat := fun {k i L} hk hin hL ↦ by
    have h := ProverX64V3Clmul.Execute.Ends.Match.word_written hm hws (by
      rw [hmem]
      exact List.mem_map.mpr ⟨_, hin, rfl⟩) h14 hk
    have ev : (Sym.load 0 (o + i + 8) 8).eval E0 = BitVec.ofNat 64 L.toNat :=
      ProverX64V3Clmul.Trace.eval_load (by rw [hbase, ← eR]; exact hL)
    rwa [ev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt L.toNat_lt,
      Nat.mod_eq_of_lt (L.toNat_lt.trans_eq (by norm_num))] at h
  have hoff := store_off hm hwf h14 hnw hmem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := one (k := 0) (i := 0) (by decide) (by cases b <;> simp [storeMem])
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  · exact one (k := 8) (i := 8) (by decide) (by cases b <;> simp [storeMem]) w1
  · exact one (k := 16) (i := 16) (by decide) (by cases b <;> simp [storeMem]) w2
  · refine WordAt.of_agree hx.count fun i hi ↦ ?_
    rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
    exact hoff _ (by omega) ⟨by omega, .inl (by omega)⟩
  · cases b
    · have hs := hx.state
      rw [hb rfl] at hs
      refine WordAt.of_agree hs fun i hi ↦ ?_
      rw [BitVec.add_assoc, show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, ← BitVec.ofNat_add]
      exact hoff _ (by omega) ⟨by omega, .inr rfl⟩
    · exact ProverX64V3Clmul.Execute.Ends.Match.word_written hm hws (n := 1) (v := .lit 2)
        (by
          rw [hmem]
          exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl⟩) h14 (by decide)

end

/-- A store to a covered cell sets the cell alone. -/
theorem stored_covered {m : Mem GPow} {a : Nat} (h : a < m.used) (w : E) :
    stored m a w = m.setCell a (storedCell (m.cells a) w) := by
  unfold stored Mem.ensure
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr h))]
  rfl

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st st' : MachineState} {a : Nat}

/-- The frame off a covered cell's window. -/
theorem Stored.frame {c : Ctx} {d d' : DataMem} {o b : BitVec 64} (hW : WinW c d o b 32) (h : Stored b d d') :
    ∀ k < 2448, d'.get? (c.R + BitVec.ofNat 64 k) = d.get? (c.R + BitVec.ofNat 64 k) := fun k hk ↦ by
  refine h _ fun hin ↦ ?_
  obtain ⟨i, hi, e⟩ := inRange_shift (a := b) (o := 0) (n := 32) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hin)
  rw [Nat.zero_add] at e
  refine hW.ok.out i hi ⟨_, List.mem_cons_self, ?_⟩
  rw [← e, ← frame_add]
  exact ProverX64V3Clmul.Hints.inRange_off0 (show k + 8 < 2456 by omega)

/-- **A store to a covered cell**, from its cut to one without a window: the objects at the memory `stored`, the
model's equation as it was; memory the same off the cell. -/
theorem EvM.store [ObPin] (hL : Layout F.c) (hK : KitImage F.c) {i : Nat} {pg of : Reg64}
    (h : EvM F (evCl i pg of) [] l m mo g st) (ha : a < mo.used) (hc : ClAt a g st.data.dmem) {o : Nat} {w : E}
    (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 o) w) {b : Bool} (hb : b = false → (mo.cells a).state = .written)
    {S : SState} (hm : Match ((evCl i pg of).envAt F.c.k g st.data) S st'.data) (hmem : S.mem = storeMem o b)
    (hws : writesWords (storeMem o b) (wsOf (storeMem o b)) = true) {i' r : Nat}
    (hpc : st'.pc = Host.addrOf (F.c.k + i'))
    (hok : edgeOk2 [] (evCl i pg of) (evB i' r) 14 S (Serial.writable ++ [(14, 0, 32)]) = true)
    (hcov : ((evCl i pg of).dirty ++ Serial.writable).all (covered [] [] (evCl i pg of) (evB i' r)) = true) :
    EvM F (evB i' r) [] l m (stored mo a w) g st' ∧
      (∀ k < 2448, st'.data.dmem.get? (F.c.R + BitVec.ofNat 64 k) = st.data.dmem.get? (F.c.R + BitVec.ofNat 64 k)) ∧
      ∀ l : List Region, l ⊆ F.own ++ F.ab → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hrs : (evCl i pg of).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨bl, σ, tb, hE⟩ := h.ev
  obtain ⟨hm0, rs, hbl, hrs0, hM, -, hso, hne, hback⟩ := hE.split hL hK
  obtain ⟨-, -, hpt, hW, hC⟩ := hE.cell hL hbl hM h.out ha
  obtain ⟨-, g65, -⟩ := mem_words h.base h.at2 hrs evT_memW hM
  -- the window is the cell
  have h46 : g 46 = cellAddr hm0.pg a := by
    obtain ⟨pa, hpa, e⟩ := hc
    rw [g65] at hpa
    obtain rfl : pa = hm0.pg (a / pageCells) := BitVec.eq_of_toNat_eq (hpa.2.symm.trans hpt.2)
    exact e
  have hR := regions_of h.base hrs
  have h0 : ((evCl i pg of).envAt F.c.k g st.data).regions[0]? = some (F.c.R - 8#64, 2456) := by
    show ((evCl i pg of).regions g)[0]? = _
    rw [hR]
    rfl
  have h14 : ((evCl i pg of).envAt F.c.k g st.data).regions[14]? = some (cellAddr hm0.pg a, 32) := by
    show ((evCl i pg of).regions g)[14]? = _
    rw [hR, ← h46]
    rfl
  have hag : Stored (cellAddr hm0.pg a) st.data.dmem st'.data.dmem := store_stored hm h.at2.wf h14 hW.ok.noWrap hmem
  have hy : CellAt st'.data.dmem (cellAddr hm0.pg a) (storedCell (mo.cells a) w) :=
    store_cell hm h.at2.wf h0 h14 hW.ok.noWrap hmem hws hw hC hb
  have hkp : Kept st.data.dmem st'.data.dmem := hm.kept_ro h.at2.wf
  have hac : a < pageCells * mo.pages := Nat.lt_of_lt_of_le ha hM.full.mem.usedLe
  have hB : MemBack F.c σ σ hm0 hm0 (gless mo) (gless (stored mo a w)) tb tb (rs ++ (F.own ++ (F.ab ++ [])))
      st.data.dmem st'.data.dmem := by
    rw [stored_covered ha]
    exact MemBack.ofCell hL hso hM hac hkp hag hy
  have hfr := hag.frame hW
  have h176 : WordAt st'.data.dmem (F.c.R + 176#64) 8 (g 45).toNat := WordAt.of_agree h.out fun x hx ↦ by
    rw [BitVec.add_assoc, show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, ← BitVec.ofNat_add]
    exact hfr _ (by omega)
  -- the template
  have hA' : At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH (evB i' r) (fun _ _ ↦ True)
      (gOf [] ((evCl i pg of).envAt F.c.k g st.data)) st' F.c.rel := by
    refine win_next_of (B := evB i' r) hL h.base h.at2 hm (rest := []) (al := []) (bd := evAligned) rfl rfl rfl hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) hok (fun x hx ↦ ?_)
      h176 (fresh2_none (show 14 ≤ 14 from Nat.le_refl 14)) (fun q hq ↦ absurd hq List.not_mem_nil)
      (evAligned_ok hL h.base (by
        show ((evB i' r).regions _)[0]? = _
        rw [regions_of (h.base.of_gOf (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl) (C := evB i' r)
          (rest := [outR]) rfl]
        rfl)) trivial
    rw [← List.append_assoc] at hx
    rcases inLim_append.mp hx with hx | hx
    · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
        (fun _ h ↦ h) x (.inl hx)).elim .inl fun h ↦ False.elim h
    · -- the cell is outer memory
      have hin := inLim_single h14 hW.ok.noWrap hx
      obtain ⟨t, ht, e⟩ := inRange_shift (a := cellAddr hm0.pg a) (o := 0) (n := 32) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hin)
      rw [Nat.zero_add] at e
      rw [e]
      exact .inr (hW.ok.out t ht)
  -- the state
  have hsoB : Sofar F.c σ (hm0.blocks (gless (stored mo a w)) ++ rs ++ F.own ++ (F.ab ++ [])) tb st'.data.dmem :=
    Sofar.congr hB.after fun b ↦ by
      simp only [List.mem_append]
      tauto
  refine ⟨⟨h.base, ⟨_, σ, tb, hback hB ⟨List.suffix_refl _, hE.room⟩ (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (base_of_at2 hA' rfl hL (hm.df.trans hE.env.base.df) hsoB)⟩, hA', h176⟩, hfr,
    fun l hl q ⟨r', hr', hin⟩ ↦ hag q fun hq ↦ ?_⟩
  -- the function's blocks are apart from the cell's page
  have hpg : (hm0.pg (a / pageCells), pageBytes) ∈ bl := by
    rw [hbl]
    exact List.mem_append_left _ ((hm0.blocks_perm (gless mo)).mem_iff.mpr (List.mem_append_left _ (page_mem hac)))
  have hd := (List.append_assoc bl F.own (F.ab ++ [])) ▸ hE.env.disj
  have hr2 : r' ∈ F.own ++ (F.ab ++ []) := by
    rw [List.append_nil]
    exact hl hr'
  have hnwq := hd.1 _ (List.mem_append_left _ hpg)
  exact not_inRange_of_apart' hnwq (hd.1 _ (List.mem_append_right _ hr2))
    ((List.pairwise_append.mp hd.2).2.2 _ hpg _ hr2) (cell_in_page hnwq hq) hin

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
