module

public import ProverAsm.Prove.Exec.G0.Regions
public import ProverAsm.Runtime.DispatchRt

/-!
# `cpu::prove_execution`'s drop tail: the frees (B2.7, G0 and G1e)

On an early `Err` (unconstrained reads, G0; `WitnessOutOfRange`, G1e) `prove_execution` drops what it was given:
`keccak_blocks`' buffer, the run's memory pages and their buffer, the unconstrained reads' buffer (unless moved into
the result) and the trace, then returns. `TailP F R rem` is the tail's fact at its cuts: the blocks `F` the tail frees
are the only ones the runtime took back since the entry, the blocks `rem` still to free are live and as at the entry,
the runtime owns only what it owned, what was unmapped or the blocks `fr`, the hole is left alone, and the result's
facts `R` hold (`R` reads only the function's bytes off the frame).

`free_leaf`: a walk's call of `free` on the next block of `rem` keeps `TailP`, the block taken off `rem`.
-/

namespace ProverAsm.Prove.Exec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The drop tail's facts** at `d` (ghosts `g`): DF clear, the hole left alone, the result's facts `R`; the
runtime at some `σ1` (`RtAt`), every block live at the entry and not in `F` live, no new block, and each block of
`rem g` live and as at the entry. -/
def TailP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr F : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (rem : (Nat → BitVec 64) → List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ R d.dmem ∧ ∃ σ1, RtAt rt σ0 m0 fr σ1 d ∧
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

/-- **A walk's call of `free` on the next block to free**: `TailP` at the cut `B` after it, the block taken off. The
leaf writes only the frame (`lim`); the regions of `A` are the function's or bytes of blocks still to free. -/
theorem free_leaf (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc)
    {A B : Cut2} {F : List (BitVec 64 × Nat)} {R : DataMem → Prop}
    {remA remB : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    {σ : List (Nat × Sym)} {p : Nat} {blk : BitVec 64 × Nat} {rest : List (BitVec 64 × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (TailP rt σ0 m0 fr F R remA) g st)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ F, b ∈ fr) (hblkF : blk ∈ F) (hrestF : ∀ c ∈ rest, c ∈ F)
    (hremA : remA g = blk :: rest) (hnd : (blk :: rest).Nodup)
    (hremB : ∀ d2, remB (gC σ [] [] (A.envAt k g st.data) d2) = rest)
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
      (TailP rt σ0 m0 fr F R remB) g' st2) st1 := by
  obtain ⟨hdf, hhole, hRd, σ1, hrt, hkl, hsub, hrem⟩ := hA.p
  rw [hremA] at hrem
  have hblk := hrem blk (List.mem_cons_self ..)
  have hblkfr : blk ∈ fr := hF blk hblkF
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
  have hlm := hla1.2.2 blk hblk.1
  have hPc : FreePre rt Sc σ1 blk.2 st1.data ∧ st1.data.df = false :=
    ⟨⟨rtpre_callee h.rt h.hS h.frStack hrsp hk01 hrt1, .inr ⟨by rw [hrdi]; exact hblk.1,
      by rw [hrdi]; exact hlm.1, by rw [hrdi]; exact hlm.2.1⟩⟩, hm.df.trans hdf⟩
  -- a block still to free, other than `blk`
  have hrestc : ∀ c ∈ rest, c ∈ σ1.live ∧ c ≠ blk ∧ c ∈ fr := fun c hc ↦
    ⟨(hrem c (List.mem_cons_of_mem _ hc)).1, fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hc), hF c (hrestF c hc)⟩
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨ InRange blk.1 blk.2 a ∨
    (st1.data.dmem.get? a).isNone
  have hRc : ∀ a, Rc a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a h' ↦ by
    rcases h' with h' | h' | h' | h'
    · rcases hrt1.2.2.2 a h' with h'' | h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inl (scratch_out h.rt h.hS hrsp h')
    · exact .inl (.inr (.inr ⟨blk, hblkfr, h'⟩))
    · exact .inr (unm_of_kept hk01 h')
  have hnotRc : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬Rc (b + BitVec.ofNat 64 i) := fun r b n hr i hi hrc ↦ by
    rcases hAreg r b n hr i hi with he | ⟨c, hc, j, hj, hcj⟩
    · rcases hRc _ hrc with h' | h'
      · exact he.2 h'
      · exact not_ent (.inr (.inl h')) he
    · obtain ⟨hcl, hne, hcfr⟩ := hrestc c hc
      rw [hcj] at hrc
      rcases hrc with h' | h' | h' | h'
      · exact hla1.1 c hcl j hj h'
      · exact h.frStack _ (scratchRet_callee h.rt h.hS hrsp (scratch_ret' h')) ⟨c, hcfr, inRange_add hj⟩
      · exact live_apart_ne hla1 hblk.1 hcl (Ne.symm hne) hj h'
      · have := (hla1.2.2 c hcl).1 j hj
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  refine Eventually.mono (At2.call hA hm hpc (hfree σ1 blk.2) hPc rfl (B := B) (H' := NoH)
    (P' := TailP rt σ0 m0 fr F R remB) (σ := σ) (res := []) (resM := []) (p := p) (lim := lim)
    (clim := []) (cp := []) (Rc := Rc) hok ?_) fun st2 h' ↦ ⟨_, h'⟩
  rintro st2 ⟨⟨σ', hcase, hhk⟩, hdf2⟩
  rw [hrdi] at hcase
  obtain ⟨hpost, hlv⟩ : RtPost rt Sc σ1 σ' (InRange blk.1 blk.2) st1.data st2.data ∧
      σ'.live = σ1.live.erase blk := by
    rcases hcase with ⟨h0, -⟩ | ⟨-, h', hl⟩
    · exact absurd h0 hlm.2.2.1
    · exact ⟨h', hl⟩
  refine ⟨⟨hpost.2.2.2.1.mono fun a h' ↦ .inr (.inl h'), hRc, hnotRc, hpost.1.2, hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none hp, (fun q hq ↦ by rw [hal] at hq; cases hq),
    (fun q hq ↦ by rw [hbd] at hq; cases hq),
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov (h'.elim id False.elim)), ?_⟩
  -- `TailP` after the call
  have hfrnot : ∀ c ∈ fr, ∀ j < c.2, ¬InLim (A.envAt k g st.data) lim (c.1 + BitVec.ofNat 64 j) :=
    fun c hc j hj hin ↦ by
      obtain ⟨i, hi, he⟩ := hfr0 _ hin
      exact h.frStack _ (he ▸ scratchRet_frame h.rt h.hS0 hi) ⟨c, hc, inRange_add hj⟩
  refine ⟨hdf2, ?_, ?_, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩,
    fun b hb hbF ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · refine hhole.trans ((HoleKept.of_sameOutside hso1 fun a ha ↦ ?_).trans hhk)
    obtain ⟨i, hi, rfl⟩ := hfr0 a ha
    exact hA.kept _ (hfent i hi).1
  · refine hR st.data.dmem st2.data.dmem hRd fun a he hnf ↦
      (ent_keep_call h hrt1 hk01 hrsp hpost (fun a ha ↦ ⟨blk, hblkfr, ha⟩) he).trans (hso1 a fun hin ↦ ?_)
    obtain ⟨i, hi, rfl⟩ := hfr0 a hin
    exact hnf (inRange_add hi)
  · rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
    · exact hrt1.2.2.2 a h'
    · exact .inr (.inl (unm_of_kept hk01 h'))
    · exact .inr (.inr ⟨blk, hblkfr, h'⟩)
  · rw [hlv]
    exact (List.mem_erase_of_ne fun (e : b = blk) ↦ hbF (by rw [e]; exact hblkF)).mpr (hkl b hb hbF)
  · rw [hlv] at hb
    exact hsub b (List.mem_of_mem_erase hb)
  · rw [hremB]
    intro c hc
    obtain ⟨hcl, hne, hcfr⟩ := hrestc c hc
    refine ⟨by rw [hlv]; exact (List.mem_erase_of_ne hne).mpr hcl, fun i hi ↦ ?_⟩
    rw [live_keep_call h hla1 hrsp hpost hcl hcfr hi (live_apart_ne hla1 hblk.1 hcl (Ne.symm hne) hi),
      hso1 _ (hfrnot c hcfr i hi)]
    exact (hrem c (List.mem_cons_of_mem _ hc)).2 i hi

end

end

end ProverAsm.Prove.Exec.G0
