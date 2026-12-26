module

public import ProverX64V3Clmul.Shim.ProveExec.G0.Regions
public import ProverAsm.Runtime.DispatchRt

/-!
# `cpu::prove_execution`'s drop tail: the frees (B2.7, G0 and G1e)

On an early `Err` (unconstrained reads, G0; `WitnessOutOfRange`, G1e) `prove_execution` drops what it was given:
`keccak_blocks`' buffer, the run's memory pages and their buffer, the unconstrained reads' buffer (unless moved into
the result) and the trace, then returns. `TailP F R rem` is the tail's fact at its cuts: the blocks `F` the tail frees
are the only ones the runtime took back since the entry, the blocks `rem` still to free are live and as at the entry,
the runtime owns only what it owned, what was unmapped or the blocks `fr`, the hole is left alone, and the result's
facts `R` hold (`R` reads only the function's bytes off the frame).

`drop_leaf`: a walk's call that gives the next blocks of `rem` back to the runtime keeps `TailP`, the blocks taken off
`rem`; `free_leaf` is its case for `free` on one block. The ghosts' facts `Gh` (a ghost the walks keep, such as the
unconstrained reads' length) ride along.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The drop tail's facts** at `d` (ghosts `g`): the ghosts' facts `Gh`, DF clear, the hole left alone, the
result's facts `R`; the runtime at some `σ1` (`RtAt`), every block live at the entry and not in `F` live, no new
block, and each block of `rem g` live and as at the entry. -/
def TailP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr F : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (Gh : (Nat → BitVec 64) → Prop) (rem : (Nat → BitVec 64) → List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh g ∧ d.df = false ∧ HoleKept m0 d ∧ R d.dmem ∧ ∃ σ1, RtAt rt σ0 m0 fr σ1 d ∧
    (∀ b ∈ σ0.live, b ∉ F → b ∈ σ1.live) ∧ (∀ b ∈ σ1.live, b ∈ σ0.live) ∧
    ∀ b ∈ rem g, b ∈ σ1.live ∧ ∀ i < b.2, d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i)

/-- `R` reads only the function's bytes off the frame. -/
def Framed (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (R : DataMem → Prop) : Prop :=
  ∀ d d', R d → (∀ a, Ent σ0 S m0 fr a → ¬InRange (base m0) (frameSize + 8) a → d'.get? a = d.get? a) → R d'

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- A range of region `0` (the frame) is in the frame. -/
theorem inLim_frame0 (h : Hyp rt S Sc σ0 m0 fr) {env : Env} (he : env.regions[0]? = some (base m0, frameSize + 8))
    {L : List (Nat × Nat × Nat)} (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) = true)
    {a : BitVec 64} (ha : InLim env L a) : ∃ i < frameSize + 8, a = base m0 + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hL q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨hr, hhi⟩ := hq'
  rw [hr, he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hbt := base_toNat (m0 := m0) (by have := h.hS0; omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega) (by omega)
  exact ⟨i, hi, rfl⟩

/-- A frame byte is in the frame. -/
theorem inRange_frame {i : Nat} (hi : i < frameSize + 8) :
    InRange (base m0) (frameSize + 8) (base m0 + BitVec.ofNat 64 i) := inRange_add hi

/-- **The function's byte off the frame is kept by a call into the runtime** whose gift is outside it. -/
theorem ent_keep_call {σ1 σ' : RtState} {d1 d2 : MachineData} {G : BitVec 64 → Prop}
    (h : Hyp rt S Sc σ0 m0 fr) (hrt : RtAt rt σ0 m0 fr σ1 d1) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = base m0) (hpost : RtPost rt Sc σ1 σ' G d1 d2) (hG : ∀ a, G a → InRegions fr a)
    {a : BitVec 64} (ha : Ent σ0 S m0 fr a) : d2.dmem.get? a = d1.dmem.get? a :=
  hpost.2.2.2.1 a fun hw ↦ by
    rcases hw with hw | hw | hw | hw
    · exact not_ent (hrt.2.2.2 a hw) ha
    · exact ha.2 (scratch_out h.rt h.hS hrsp hw)
    · exact ha.2 (.inr (.inr (hG a hw)))
    · exact not_ent (.inr (.inl (unm_of_kept hk hw))) ha

/-- A live block's byte is kept by a call into the runtime whose gift misses it, entered at the frame's base. -/
theorem live_keep_call {σ1 σ' : RtState} {d1 d2 : MachineData} {G : BitVec 64 → Prop}
    (h : Hyp rt S Sc σ0 m0 fr) (hla : LiveApart σ1 d1.dmem) (hrsp : rspOf d1 = base m0)
    (hpost : RtPost rt Sc σ1 σ' G d1 d2) {c : BitVec 64 × Nat} (hc : c ∈ σ1.live) (hcf : c ∈ fr)
    {i : Nat} (hi : i < c.2) (hG : ¬G (c.1 + BitVec.ofNat 64 i)) :
    d2.dmem.get? (c.1 + BitVec.ofNat 64 i) = d1.dmem.get? (c.1 + BitVec.ofNat 64 i) :=
  hpost.2.2.2.1 _ fun hw ↦ by
    rcases hw with hw | hw | hw | hw
    · exact hla.1 c hc i hi hw
    · exact h.frStack _ (scratchRet_callee h.rt h.hS hrsp
        (by unfold scratch at hw; unfold scratchRet InRange at *; omega)) ⟨c, hcf, inRange_add hi⟩
    · exact hG hw
    · have := (hla.2.2 c hc).1 i hi
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this

/-- Two live blocks, distinct, of a list without duplicates: their bytes are apart. -/
theorem live_apart_ne {σ1 : RtState} {d : DataMem} (hla : LiveApart σ1 d) {b c : BitVec 64 × Nat}
    (hb : b ∈ σ1.live) (hc : c ∈ σ1.live) (hne : b ≠ c) {i : Nat} (hi : i < c.2) :
    ¬InRange b.1 b.2 (c.1 + BitVec.ofNat 64 i) :=
  fun hin ↦ live_not_both hla hb hc hne hin (inRange_add hi)

omit [Host] in
/-- A callee's scratch byte is on its stack. -/
theorem scratch_ret' {d : MachineData} {S : Nat} {a : BitVec 64} (h : scratch d S a) : scratchRet d S a := by
  unfold scratch at h
  unfold scratchRet InRange at *
  omega

/-- **A walk's call that gives the next blocks `bs` of `rem` back to the runtime**: `TailP` at the cut `B` after it,
`bs` taken off. The callee's precondition follows from the runtime's at the frame's base, DF clear, the blocks still
to free live and as at the entry, and the runtime's ownership (`hPc`); its return gives exactly `bs` back (`hQ`). The
leaf writes only the frame (`lim`); the regions of `A` are the function's or bytes of the blocks `rest` left. -/
theorem drop_leaf (h : Hyp rt S Sc σ0 m0 fr)
    {A B : Cut2} {F : List (BitVec 64 × Nat)} {R : DataMem → Prop} {GhA GhB : (Nat → BitVec 64) → Prop}
    {remA remB : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    {σ : List (Nat × Sym)} {p : Nat} {bs rest : List (BitVec 64 × Nat)} {l : Label}
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (TailP rt σ0 m0 fr F R GhA remA) g st)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ F, b ∈ fr) (hbsF : ∀ b ∈ bs, b ∈ F) (hrestF : ∀ c ∈ rest, c ∈ F)
    (hremA : remA g = bs ++ rest) (hnd : (bs ++ rest).Nodup)
    (hremB : ∀ d2, remB (gC σ [] [] (A.envAt k g st.data) d2) = rest)
    (hGh : ∀ d2, GhA g → GhB (gC σ [] [] (A.envAt k g st.data) d2))
    (he0 : (A.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8))
    (hAreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) ∨
        ∃ c ∈ rest, ∃ j < c.2, b + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 j)
    (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hrsp : rspOf st1.data = base m0)
    (hspec : ∀ σ1, Spec (Kraken.Labels.label! l) (Pc σ1) (Qc σ1))
    (hPc : ∀ σ1, RtPre rt Sc σ1 st1.data → st1.data.df = false →
      (∀ b ∈ bs ++ rest, b ∈ σ1.live ∧
        ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i)) →
      (∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions fr a) → Pc σ1 st1.data)
    (hQ : ∀ σ1 d2, Pc σ1 st1.data → Qc σ1 st1.data d2 → ∃ σ', RtPost rt Sc σ1 σ' (InRegions bs) st1.data d2 ∧
      HoleKept st1.data d2 ∧ d2.df = false ∧ (∀ b ∈ σ'.live, b ∈ σ1.live) ∧ ∀ b ∈ σ1.live, b ∉ bs → b ∈ σ'.live)
    (hwl : writesWithin S' lim = true)
    (hL : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) = true)
    (hok : callOk2 σ [] [] A B p S' lim [] [] = true) (hp : B.rs.length ≤ p)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim ++ []).all (covered σ (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH B
      (TailP rt σ0 m0 fr F R GhB remB) g' st2) st1 := by
  obtain ⟨hgh, hdf, hhole, hRd, σ1, hrt, hkl, hsub, hrem⟩ := hA.p
  rw [hremA] at hrem
  have hmemF : ∀ b ∈ bs ++ rest, b ∈ F := fun b hb ↦ (List.mem_append.mp hb).elim (hbsF b) (hrestF b)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hfr0 : ∀ a, InLim (A.envAt k g st.data) lim a → ∃ i < frameSize + 8, a = base m0 + BitVec.ofNat 64 i :=
    fun a ha ↦ inLim_frame0 h he0 hL ha
  have hfent : ∀ i < frameSize + 8, Ent σ0 S m0 fr (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame h.rt h.hS0 h.frStack hi
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ by obtain ⟨i, hi, rfl⟩ := hfr0 a ha; exact not_ent hf (hfent i hi))
    (fun l hl i hi ha ↦ by
      obtain ⟨j, hj, he⟩ := hfr0 _ ha
      exact h.rt.2.2.2.2.2 l hl i hi (he ▸ scratchRet_frame h.rt h.hS0 hj))
  have hla1 := hrt1.2.1
  have hfrnot : ∀ c ∈ fr, ∀ j < c.2, ¬InLim (A.envAt k g st.data) lim (c.1 + BitVec.ofNat 64 j) :=
    fun c hc j hj hin ↦ by
      obtain ⟨i, hi, he⟩ := hfr0 _ hin
      exact h.frStack _ (he ▸ scratchRet_frame h.rt h.hS0 hi) ⟨c, hc, inRange_add hj⟩
  have hrem1 : ∀ b ∈ bs ++ rest, b ∈ σ1.live ∧
      ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb ↦ ⟨(hrem b hb).1, fun i hi ↦ by
      rw [hso1 _ (hfrnot b (hF b (hmemF b hb)) i hi)]
      exact (hrem b hb).2 i hi⟩
  have hPc1 : Pc σ1 st1.data :=
    hPc σ1 (rtpre_callee h.rt h.hS h.frStack hrsp hk01 hrt1) (hm.df.trans hdf) hrem1 hrt1.2.2.2
  have hbsfr : ∀ a, InRegions bs a → InRegions fr a := fun a ⟨b, hb, ha⟩ ↦ ⟨b, hF b (hbsF b hb), ha⟩
  -- a block still to free after `bs` is live, not one of `bs`, and of `fr`
  have hrestc : ∀ c ∈ rest, c ∈ σ1.live ∧ c ∉ bs ∧ c ∈ fr := fun c hc ↦
    ⟨(hrem c (List.mem_append_right _ hc)).1, fun hcb ↦ (List.nodup_append.mp hnd).2.2 c hcb c hc rfl,
      hF c (hrestF c hc)⟩
  -- a byte of a block still to free after `bs` is in none of `bs`
  have hnotbs : ∀ c ∈ rest, ∀ j < c.2, ¬InRegions bs (c.1 + BitVec.ofNat 64 j) := fun c hc j hj ⟨b, hb, hin⟩ ↦ by
    obtain ⟨hcl, hcb, -⟩ := hrestc c hc
    exact live_apart_ne hla1 (hrem b (List.mem_append_left _ hb)).1 hcl (fun e ↦ hcb (e ▸ hb)) hj hin
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨ InRegions bs a ∨
    (st1.data.dmem.get? a).isNone
  have hRc : ∀ a, Rc a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a h' ↦ by
    rcases h' with h' | h' | h' | h'
    · rcases hrt1.2.2.2 a h' with h'' | h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inl (scratch_out h.rt h.hS hrsp h')
    · exact .inl (.inr (.inr (hbsfr a h')))
    · exact .inr (unm_of_kept hk01 h')
  have hnotRc : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬Rc (b + BitVec.ofNat 64 i) := fun r b n hr i hi hrc ↦ by
    rcases hAreg r b n hr i hi with he | ⟨c, hc, j, hj, hcj⟩
    · rcases hRc _ hrc with h' | h'
      · exact he.2 h'
      · exact not_ent (.inr (.inl h')) he
    · obtain ⟨hcl, -, hcfr⟩ := hrestc c hc
      rw [hcj] at hrc
      rcases hrc with h' | h' | h' | h'
      · exact hla1.1 c hcl j hj h'
      · exact h.frStack _ (scratchRet_callee h.rt h.hS hrsp (scratch_ret' h')) ⟨c, hcfr, inRange_add hj⟩
      · exact hnotbs c hc j hj h'
      · have := (hla1.2.2 c hcl).1 j hj
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  refine Eventually.mono (At2.call hA hm hpc (hspec σ1) hPc1 rfl (B := B) (H' := NoH)
    (P' := TailP rt σ0 m0 fr F R GhB remB) (σ := σ) (res := []) (resM := []) (p := p) (lim := lim)
    (clim := []) (cp := []) (Rc := Rc) hok ?_) fun st2 h' ↦ ⟨_, h'⟩
  intro st2 hq
  obtain ⟨σ', hpost, hhk, hdf2, hsub', hkeep'⟩ := hQ σ1 st2.data hPc1 hq
  refine ⟨⟨hpost.2.2.2.1.mono fun a h' ↦ .inr (.inl h'), hRc, hnotRc, hpost.1.2, hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none hp, (fun q hq ↦ by rw [hal] at hq; cases hq),
    (fun q hq ↦ by rw [hbd] at hq; cases hq),
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov (h'.elim id False.elim)), ?_⟩
  -- `TailP` after the call
  refine ⟨hGh _ hgh, hdf2, ?_, ?_, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩,
    fun b hb hbF ↦ hkeep' b (hkl b hb hbF) fun hbs ↦ hbF (hbsF b hbs), fun b hb ↦ hsub b (hsub' b hb), ?_⟩
  · refine hhole.trans ((HoleKept.of_sameOutside hso1 fun a ha ↦ ?_).trans hhk)
    obtain ⟨i, hi, rfl⟩ := hfr0 a ha
    exact hA.kept _ (hfent i hi).1
  · refine hR st.data.dmem st2.data.dmem hRd fun a he hnf ↦
      (ent_keep_call h hrt1 hk01 hrsp hpost hbsfr he).trans (hso1 a fun hin ↦ ?_)
    obtain ⟨i, hi, rfl⟩ := hfr0 a hin
    exact hnf (inRange_add hi)
  · rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
    · exact hrt1.2.2.2 a h'
    · exact .inr (.inl (unm_of_kept hk01 h'))
    · exact .inr (.inr (hbsfr a h'))
  · rw [hremB]
    intro c hc
    obtain ⟨hcl, hcb, hcfr⟩ := hrestc c hc
    refine ⟨hkeep' c hcl hcb, fun i hi ↦ ?_⟩
    rw [live_keep_call h hla1 hrsp hpost hcl hcfr hi (hnotbs c hc i hi), hso1 _ (hfrnot c hcfr i hi)]
    exact (hrem c (List.mem_append_right _ hc)).2 i hi

/-- `RtPost` with a larger gift. -/
theorem RtPost.mono_gift {σ σ' : RtState} {G G' : BitVec 64 → Prop} {d d' : MachineData}
    (h : RtPost rt Sc σ σ' G d d') (hG : ∀ a, G a → G' a) : RtPost rt Sc σ σ' G' d d' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h' ↦ h'.imp_right (Or.imp_right (Or.imp_left (hG a))),
    fun a ha ↦ (h.2.2.2.2.1 a ha).imp_right (Or.imp_right (hG a)), h.2.2.2.2.2⟩

/-- **A walk's call of `free` on the next block to free**: `drop_leaf` for `free` on one block. -/
theorem free_leaf (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc)
    {A B : Cut2} {F : List (BitVec 64 × Nat)} {R : DataMem → Prop} {GhA GhB : (Nat → BitVec 64) → Prop}
    {remA remB : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    {σ : List (Nat × Sym)} {p : Nat} {blk : BitVec 64 × Nat} {rest : List (BitVec 64 × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (TailP rt σ0 m0 fr F R GhA remA) g st)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ F, b ∈ fr) (hblkF : blk ∈ F) (hrestF : ∀ c ∈ rest, c ∈ F)
    (hremA : remA g = blk :: rest) (hnd : (blk :: rest).Nodup)
    (hremB : ∀ d2, remB (gC σ [] [] (A.envAt k g st.data) d2) = rest)
    (hGh : ∀ d2, GhA g → GhB (gC σ [] [] (A.envAt k g st.data) d2))
    (he0 : (A.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8))
    (hAreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) ∨
        ∃ c ∈ rest, ∃ j < c.2, b + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 j)
    (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hrsp : rspOf st1.data = base m0) (hrdi : reg st1.data .rdi = blk.1)
    (hwl : writesWithin S' lim = true)
    (hL : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) = true)
    (hok : callOk2 σ [] [] A B p S' lim [] [] = true) (hp : B.rs.length ≤ p)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim ++ []).all (covered σ (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH B
      (TailP rt σ0 m0 fr F R GhB remB) g' st2) st1 :=
  drop_leaf (bs := [blk]) (l := "free")
    (Pc := fun σ1 m ↦ (FreePre rt Sc σ1 blk.2 m ∧ m.df = false) ∧ blk ∈ σ1.live)
    (Qc := fun σ1 m m' ↦ FreePost rt Sc σ1 blk.2 m m' ∧ m'.df = false) h hA hR hF
    (fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact hblkF) hrestF hremA hnd hremB hGh he0 hAreg hm hpc hrsp
    (fun σ1 m hm ↦ hfree σ1 blk.2 m hm.1)
    (fun σ1 hrt hdf hrem _ ↦ by
      have hl := (hrem blk (List.mem_cons_self ..)).1
      have hlm := hrt.2.2.1.2.2 blk hl
      exact ⟨⟨⟨hrt, .inr ⟨by rw [hrdi]; exact hl, by rw [hrdi]; exact hlm.1, by rw [hrdi]; exact hlm.2.1⟩⟩, hdf⟩,
        hl⟩)
    (fun σ1 d2 ⟨⟨⟨hrt, _⟩, _⟩, hl⟩ ⟨⟨σ', hcase, hhk⟩, hdf2⟩ ↦ by
      rw [hrdi] at hcase
      rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hlv⟩
      · exact absurd h0 (hrt.2.2.1.2.2 blk hl).2.2.1
      · refine ⟨σ', RtPost.mono_gift hpost fun a ha ↦ ⟨blk, List.mem_singleton_self _, ha⟩, hhk, hdf2,
          fun b hb ↦ List.mem_of_mem_erase (by rw [← hlv]; exact hb), fun b hb hbs ↦ ?_⟩
        rw [hlv]
        exact (List.mem_erase_of_ne fun e ↦ hbs (by rw [e]; exact List.mem_singleton_self _)).mpr hb)
    hwl hL hok hp hal hbd hcov

end

end

end ProverX64V3Clmul.Shim.ProveExec.G0
