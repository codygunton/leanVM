module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Keep

/-!
# The staging's phases: a chain, then `run_group` (x86-64)

- `phase90`, `phase127`: a chain of the staging whose end is checked (`check90`, `check127`) takes
  the machine to `b90` (or `b127`) at a template holding what the next step reads (`End90`,
  `End127`).
- `skept_slay`, `skept_lay`: a chain and `run_group` keep memory as `StageSpec` says (`SKept`): the
  frame's words a task keeps and the weights' headers are words both templates hold
  (`same_word`); the read-only regions are kept; the rest is outside the regions.
- `var_bytes`, `lit_wordAt`: a template's words as memory.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt wordOf addrOf)
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- **A chain's end at `b90`** for group `half` of `(r, zs)`, from `T`. -/
def End90 (T Te : CutT) (r zs half : Nat) : Prop :=
  startOk T = true ∧ Te.regs.lookup .r14 = some (.label jt0) ∧ Te.regs.lookup .r10 = some (.lit half) ∧
    (Te.regs.lookup .rax).bind lowByte = some (if half = 0 then 1 else 0) ∧
    ∀ w ∈ need90 T r zs half, w ∈ Te.words

/-- **The last chain's end at `b127`**, from `T`. -/
def End127 (T Te : CutT) : Prop := startOk T = true ∧ ∀ w ∈ need127 T, w ∈ Te.words

end

public section

theorem check90_spec {T : CutT} {i : Nat} {plan : List SStep} {r zs half : Nat}
    (h : check90 T i plan r zs half = true) :
    ∃ Te, chainS T i plan = some (Te, b90Offset) ∧ End90 T Te r zs half := by
  unfold check90 at h
  split at h
  · rename_i Te ie hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    subst h2
    exact ⟨Te, hc, h1, h3, h4, h5, subWords_sound _ _ h6⟩
  · cases h

theorem check127_spec {T : CutT} {i : Nat} {plan : List SStep} (h : check127 T i plan = true) :
    ∃ Te, chainS T i plan = some (Te, b127Offset) ∧ End127 T Te := by
  unfold check127 at h
  split at h
  · rename_i Te ie hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h2
    exact ⟨Te, hc, h1, subWords_sound _ _ h3⟩
  · cases h

/-- The frame's words a task keeps cover `StageKeep`. -/
theorem kw_cover : ∀ p ∈ [(16, 8), (240, 16), (464, 32), (528, 16), (3680, 64)], ∀ t < p.2,
    ∃ o ∈ kwOffs, ∃ i < 8, p.1 + t = o + i := by
  decide

/-- **A byte `StageKeep` names** is a byte of one of the frame's words a task keeps. -/
theorem stageKeep_cases {F p : BitVec 64} (h : StageKeep F p) :
    ∃ o ∈ kwOffs, ∃ i < 8, p = F + BitVec.ofNat 64 (o + i) := by
  have hcase : ∀ c n, (c, n) ∈ [(16, 8), (240, 16), (464, 32), (528, 16), (3680, 64)] →
      InRange (F + BitVec.ofNat 64 c) n p → ∃ o ∈ kwOffs, ∃ i < 8, p = F + BitVec.ofNat 64 (o + i) := by
    intro c n hm hr
    unfold InRange at hr
    obtain ⟨o, ho, i, hi, he⟩ := kw_cover (c, n) hm _ hr
    refine ⟨o, ho, i, hi, ?_⟩
    rw [← he, ← addr_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  unfold StageKeep at h
  rcases h with h | h | h | h | h
  · exact hcase 16 8 (by simp) h
  · exact hcase 240 16 (by simp) h
  · exact hcase 464 32 (by simp) h
  · exact hcase 528 16 (by simp) h
  · exact hcase 3680 64 (by simp) h

section
variable [Kraken.Labels]

/-- A literal word of a template as memory. -/
theorem lit_wordAt {L : Layout} {T : CutT} {V : Nat → BitVec 64} {m : MachineData} (h : AtCut L T V m)
    {r o x : Nat} (hw : (⟨r, o, 8, .lit x⟩ : Write) ∈ T.words) (hx : x < 2 ^ 64) :
    WordAt m.dmem ((L.env m V).base r + BitVec.ofNat 64 o) 8 x := by
  have := h.wordAt hw
  rwa [show (Sym.lit x).eval (L.env m V) = BitVec.ofNat 64 x from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx] at this

/-- **A variable word read off memory `d`** is `d`'s bytes. -/
theorem var_bytes {L : Layout} {T : CutT} {V : Nat → BitVec 64} {m : MachineData} (h : AtCut L T V m)
    {r o v : Nat} (hw : (⟨r, o, 8, .var v⟩ : Write) ∈ T.words) {d : DataMem} {a : BitVec 64}
    (hV : V v = rd d a) (hM : Mapped d a 8) {i : Nat} (hi : i < 8) :
    m.dmem.get? ((L.env m V).base r + BitVec.ofNat 64 (o + i)) = d.get? (a + BitVec.ofNat 64 i) := by
  rw [h.word hw hi, byte_rd hM hi]
  show some (byteOf (V v) i) = some (byteOf (rd d a) i)
  rw [hV]

/-- The staging's frame and box where RSP and R15 are. -/
theorem slay_base0 (m : MachineData) (V : Nat → BitVec 64) : (slay.env m V).base 0 = reg m .rsp := rfl
theorem slay_base1 (m : MachineData) (V : Nat → BitVec 64) : (slay.env m V).base 1 = reg m .r15 := rfl

theorem slay_at_regs {m m' : MachineData} {V : Nat → BitVec 64} (h : slay.at m' V = slay.at m V) :
    reg m' .rsp = reg m .rsp ∧ reg m' .r15 = reg m .r15 := by
  simp only [Layout.at, slay, List.map_cons, List.map_append, List.cons_append, List.cons.injEq,
    Prod.mk.injEq, Base.addr] at h
  exact ⟨h.1.1, h.2.1.1⟩

theorem lay_at_regs {m m' : MachineData} {V : Nat → BitVec 64} (h : lay.at m' V = lay.at m V) :
    reg m' .rsp = reg m .rsp ∧ reg m' .r15 = reg m .r15 := by
  simp only [Layout.at, lay, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
    Base.addr] at h
  exact ⟨h.1.1, h.2.1.1⟩

omit [Kraken.Labels] in
/-- A byte of a region, at its offset. -/
theorem in_region {env : Env} (hwf : env.WFRo) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) {p : BitVec 64} (h1 : b.toNat ≤ p.toNat) (h2 : p.toNat < b.toNat + n) :
    ∃ t < n, p = b + BitVec.ofNat 64 t :=
  ⟨p.toNat - b.toNat, by omega, Env.addr_in_ro hwf hb h1⟩

end

section
variable [Host]

omit [Host] in
theorem startOk_spec {T : CutT} (h : startOk T = true) :
    (∀ o ∈ kwOffs, ∃ w ∈ T.words, w.r = 0 ∧ w.off = o ∧ w.n = 8 ∧ closedB w.v = true ∧ w ∈ keepW T) ∧
    (∀ u < 12, ∃ w ∈ T.words, w.r = 1 ∧ w.off = 30016 + 8 * u ∧ w.n = 8 ∧ closedB w.v = true ∧
      w ∈ hdrW T) := by
  simp only [startOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_range, List.mem_append] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun o ho ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨w, hw, hwo⟩ := h1 o ho
    have hw' := List.mem_filter.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw'
    exact ⟨w, hw'.1, hw'.2.1.1, hwo, hw'.2.1.2, h3 w (.inl hw), hw⟩
  · obtain ⟨w, hw, hwo, hwn⟩ := h2 u hu
    have hw' := List.mem_filter.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw'
    exact ⟨w, hw'.1, hw'.2.1, hwo, hwn, h3 w (.inr hw), hw⟩

/-- **A chain keeps memory as `StageSpec` says**: the frame's words a task keeps and the weights'
headers are words of both templates, the read-only regions are kept, the rest is outside. -/
theorem skept_slay {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {m m' : MachineData} {T Te : CutT}
    (hFN : (G.F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hFal : G.F.toNat % 32 = 0)
    (hrsp : reg m .rsp = G.F) (hr15 : reg m .r15 = G.box)
    (hA0 : AtCut slay T (Vread m.dmem G pk) m) (hA : AtCut slay Te (Vread m.dmem G pk) m')
    (hk : Keeps slay (Vread m.dmem G pk) m m') (hst : startOk T = true)
    (hsub : ∀ w ∈ keepW T ++ hdrW T, w ∈ Te.words) : SKept G.F G.box m.dmem m'.dmem := by
  intro p hbox hfr
  obtain ⟨hkw, hhd⟩ := startOk_spec hst
  obtain ⟨hfb1, hfb2⟩ := frame_base hFN hFal
  have hb0 : (slay.env m (Vread m.dmem G pk)).base 0 = G.F := (slay_base0 _ _).trans hrsp
  have hb1 : (slay.env m (Vread m.dmem G pk)).base 1 = G.box := (slay_base1 _ _).trans hr15
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (n : Nat), (slay.env m (Vread m.dmem G pk)).regions[r]? = some (b, n) ∧
      b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + n
  · obtain ⟨r, b, n, hb, h1, h2⟩ := hin
    obtain ⟨t, ht, rfl⟩ := in_region hA0.1 hb h1 h2
    have hr21 : r < 21 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [Layout.env_regions, Layout.at, slay, lcpiNs] using this
    by_cases hro : r ∈ slay.ro
    · exact hk.2.2.1 r b n hb hro t ht
    have hr2 : r = 0 ∨ r = 1 := by
      by_contra hc
      apply hro
      show r ∈ [2, 3, 4, 5] ++ (List.range 15).map (· + 6)
      rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ 6 ≤ r by omega) with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨r - 6, List.mem_range.mpr (by omega), by omega⟩)
    rcases hr2 with rfl | rfl
    · -- The frame: a byte of a word a task keeps.
      have hbn : b = G.F ∧ n = 6304 := by
        have hb' := hb
        simp only [Layout.env_regions, Layout.at, slay, List.map_cons, List.map_append, List.cons_append,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, Base.addr] at hb'
        exact ⟨hb'.1.symm.trans hrsp, hb'.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hbn
      have hkp : StageKeep G.F (G.F + BitVec.ofNat 64 t) := by
        by_contra hn
        refine hfr ⟨inRange_frame hFN hFal ?_, hn⟩
        unfold InRange
        rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ht
      obtain ⟨o, ho, i, hi, he⟩ := stageKeep_cases hkp
      obtain ⟨w, hwT, hwr, hwo, hwn, hwc, hwk⟩ := hkw o ho
      have := same_word hA0 hA hk.1 hwT (hsub w (List.mem_append_left _ hwk)) hwc (i := i) (by omega)
      rw [hwr, hb0, hwo] at this
      rw [he]
      exact this
    · -- The box: a byte of the weights' headers.
      have hbn : b = G.box ∧ n = 30112 := by
        have hb' := hb
        simp only [Layout.env_regions, Layout.at, slay, List.map_cons, List.map_append, List.cons_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
          Base.addr] at hb'
        exact ⟨hb'.1.symm.trans hr15, hb'.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hbn
      have hboxN := hA0.1.noWrap 1 _ _ hb
      have ht30 : 30016 ≤ t := by
        by_contra hc
        apply hbox
        unfold InRange
        rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨w, hwT, hwr, hwo, hwn, hwc, hwk⟩ := hhd ((t - 30016) / 8) (by omega)
      have := same_word hA0 hA hk.1 hwT (hsub w (List.mem_append_right _ hwk)) hwc
        (i := (t - 30016) % 8) (by omega)
      rw [hwr, hb1, hwo, show 30016 + 8 * ((t - 30016) / 8) + (t - 30016) % 8 = t by omega] at this
      exact this
  · refine hk.2.1 p fun r b n hb hc ↦ hin ⟨r, b, n, hb, hc⟩

omit [Host] in
/-- A frame word of `run_group`'s prologue template, its variable. -/
theorem t90_var {half o : Nat} (ho : o % 8 = 0) (ho1 : o / 8 ≠ 1) (ho2 : o < 6304) :
    (⟨0, o, 8, .var (o / 8)⟩ : Write) ∈ (T90 half).words := by
  simp only [T90]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨o / 8, List.mem_range.mpr (by omega), ?_⟩)))
  rw [ite_eq_right_of_eq_false _ _ (eq_false ho1), show 8 * (o / 8) = o by omega]

/-- **`run_group` keeps memory as `StageSpec` says**: the frame's words a task keeps are variable
words of both templates, the tables are read-only, the rest is outside. -/
theorem skept_lay {G : Geo} {m m' : MachineData} {half : Nat} {V : Nat → BitVec 64}
    (hFN : (G.F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hFal : G.F.toNat % 32 = 0)
    (hrsp : reg m .rsp = G.F) (hr15 : reg m .r15 = G.box)
    (hA0 : AtCut lay (T90 half) V m) (hA : AtCut lay (Tend half) V m') (hk : Keeps lay V m m')
    (htend : tendOk half = true) : SKept G.F G.box m.dmem m'.dmem := by
  intro p hbox hfr
  obtain ⟨hfb1, hfb2⟩ := frame_base hFN hFal
  have htend' : ∀ o ∈ kwOffs, (⟨0, o, 8, .var (o / 8)⟩ : Write) ∈ (Tend half).words := fun o ho ↦ by
    simp only [tendOk, Bool.and_eq_true, List.all_eq_true, List.elem_iff] at htend
    exact htend.2 o (List.mem_append_left _ (List.mem_append_left _ ho))
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (n : Nat), (lay.env m V).regions[r]? = some (b, n) ∧ b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + n
  · obtain ⟨r, b, n, hb, h1, h2⟩ := hin
    obtain ⟨t, ht, rfl⟩ := in_region hA0.1 hb h1 h2
    have hr4 : r < 4 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [Layout.env_regions, Layout.at, lay] using this
    by_cases hro : r ∈ lay.ro
    · exact hk.2.2.1 r b n hb hro t ht
    have hr2 : r = 0 ∨ r = 1 := by
      by_contra hc
      exact hro (by show r ∈ [2, 3]; simp; omega)
    rcases hr2 with rfl | rfl
    · have hbn : b = G.F ∧ n = 6304 := by
        have hb' := hb
        simp only [Layout.env_regions, Layout.at, lay, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq, Base.addr] at hb'
        exact ⟨hb'.1.symm.trans hrsp, hb'.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hbn
      have hkp : StageKeep G.F (G.F + BitVec.ofNat 64 t) := by
        by_contra hn
        refine hfr ⟨inRange_frame hFN hFal ?_, hn⟩
        unfold InRange
        rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ht
      obtain ⟨o, ho, i, hi, he⟩ := stageKeep_cases hkp
      have hoo : o % 8 = 0 ∧ o / 8 ≠ 1 ∧ o < 6304 :=
        (show ∀ o ∈ kwOffs, o % 8 = 0 ∧ o / 8 ≠ 1 ∧ o < 6304 by decide) o ho
      have := same_word hA0 hA hk.1 (t90_var hoo.1 hoo.2.1 hoo.2.2) (htend' o ho) rfl (i := i) hi
      rw [lay_base0, hrsp] at this
      rw [he]
      exact this
    · have hbn : b = G.box ∧ n = 30016 := by
        have hb' := hb
        simp only [Layout.env_regions, Layout.at, lay, List.map_cons, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, Base.addr] at hb'
        exact ⟨hb'.1.symm.trans hr15, hb'.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hbn
      have hboxN := hA0.1.noWrap 1 _ _ hb
      exact absurd (by unfold InRange; rw [add_sub_cancel_left, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; exact ht) hbox
  · exact hk.2.1 p fun r b n hb hc ↦ hin ⟨r, b, n, hb, hc⟩

end

section
variable [Host] {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64}

/-- **A chain to `b90`**, its end checked: the machine at `b90` at a template holding what the next
step reads. -/
theorem phase90 {k : Nat} (hp : Placed code k) {T : CutT} {i : Nat}
    {plan : List SStep} {r zs half : Nat} (hc : check90 T i plan r zs half = true)
    {block : ℕ → BitVec 64} (st : MachineState) (hpc : st.pc = Host.addrOf (k + i))
    (hA : AtCut slay T (Vread st.data.dmem G pk) st.data)
    (hE : EmbV (Vread st.data.dmem G pk) block plan) (hB : BlockAt (Vread st.data.dmem G pk) block st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b90Offset) ∧
      ∃ Te, End90 T Te r zs half ∧ AtCut slay Te (Vread st.data.dmem G pk) st'.data ∧
        Keeps slay (Vread st.data.dmem G pk) st.data st'.data) st :=
  let ⟨Te, hch, hend⟩ := check90_spec hc
  (stage_ok hp plan T i st hch hE hpc hA hB).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, Te, hend, h2, h3⟩

/-- **The last chain**, to `b127`. -/
theorem phase127 {k : Nat} (hp : Placed code k) {T : CutT} {i : Nat} {plan : List SStep}
    (hc : check127 T i plan = true) {block : ℕ → BitVec 64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + i)) (hA : AtCut slay T (Vread st.data.dmem G pk) st.data)
    (hE : EmbV (Vread st.data.dmem G pk) block plan) (hB : BlockAt (Vread st.data.dmem G pk) block st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b127Offset) ∧
      ∃ Te, End127 T Te ∧ AtCut slay Te (Vread st.data.dmem G pk) st'.data ∧
        Keeps slay (Vread st.data.dmem G pk) st.data st'.data) st :=
  let ⟨Te, hch, hend⟩ := check127_spec hc
  (stage_ok hp plan T i st hch hE hpc hA hB).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, Te, hend, h2, h3⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
