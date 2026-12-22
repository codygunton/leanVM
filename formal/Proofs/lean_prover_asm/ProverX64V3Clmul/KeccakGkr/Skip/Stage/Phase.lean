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
theorem stageKeep_cases {F p : BitVec 64} (hF : F.toNat + 3744 ≤ 2 ^ 64) (h : StageKeep F p) :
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
  rfl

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

/-- A byte of a region, at its offset. -/
theorem in_region {env : Env} (hwf : env.WFRo) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) {p : BitVec 64} (h1 : b.toNat ≤ p.toNat) (h2 : p.toNat < b.toNat + n) :
    ∃ t < n, p = b + BitVec.ofNat 64 t :=
  ⟨p.toNat - b.toNat, by omega, Env.addr_in_ro hwf hb h1⟩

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
