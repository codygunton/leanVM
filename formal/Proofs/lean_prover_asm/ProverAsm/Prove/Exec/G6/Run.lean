module

public import ProverAsm.Prove.Exec.G0.Tail
public import ProverAsm.Prove.Exec.G6.Base

/-!
# `cpu::prove_execution`, pieces G6 to G9: the cuts' fact and the `free` step

`GP rt σ0 m0 fr Q` is the fact at every cut of G6 to G9 (`P` of `At2`): DF clear, the hole left alone, the runtime at
some `σ1` (`RtAt`: owning only what it owned, what was unmapped at the entry, or bytes of the blocks `fr` the
function is handed and frees), every block live at the entry and not in `fr` still live, and the piece's own facts
`Q σ1 g d` (the blocks the function holds, the model's values).

`Held m0 fr c`: the block `c` is the function's to free, each byte unmapped at the entry (a block handed out since)
or a byte of `fr`.

`free_step` / `free_stepAt`: a walk's call of `free` (direct, or through a register holding `free`'s address) on a
live held block `blk` reaches the cut `B` after it with `GP … Q'`, `blk` no longer live, given that the regions of the
cut before the call are the function's bytes (`Ent`) or bytes of other held live blocks, and that `Q'` follows from
`Q` across the call (`hQ'`: memory kept outside the walk's frame writes and the call's footprint).
-/

namespace ProverAsm.Prove.Exec.G6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Prove.Exec
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept)
open ProverAsm.Prove.Exec.G0 (Hyp inLim_frame0 ent_keep_call live_keep_call live_apart_ne scratch_ret')

set_option linter.unusedSectionVars false

@[expose] public section

/-- A label's address. -/
abbrev labAddr [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.Labels.label! l).toBitVec

/-- **The fact at G6 to G9's cuts**: DF clear, the hole left alone, the runtime at some `σ1`, every block live at the
entry and not in `fr` live, and `Q σ1 g d`. -/
def GP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (Q : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 fr σ1 d ∧
    (∀ b ∈ σ0.live, b ∉ fr → b ∈ σ1.live) ∧ Q σ1 g d

/-- **A block the function frees**: each byte unmapped at the entry (handed out since) or a byte of `fr`. -/
def Held (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (c : BitVec 64 × Nat) : Prop :=
  ∀ a, InRange c.1 c.2 a → Unm m0 a ∨ InRegions fr a

/-- **A leaf's writes are the function's bytes**: every byte of `lim`'s ranges is the function's (`Ent`) and none of
the runtime's GOT slots. -/
def LimOk [Kraken.Labels] (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (env : Env)
    (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ a, InLim env lim a → Ent σ0 S m0 fr a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i

/-- The callee's footprint at a `free` of `blk` entered at `d1`: the runtime's memory, the callee's stack, the block,
unmapped bytes. -/
def FreeRc (σ1 : RtState) (Sc : Nat) (d1 : MachineData) (blk : BitVec 64 × Nat) (a : BitVec 64) : Prop :=
  σ1.own a ∨ scratch d1 Sc a ∨ InRange blk.1 blk.2 a ∨ (d1.dmem.get? a).isNone

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- A byte of the call's stack was data memory at the entry. -/
theorem not_unm_stack (h : Hyp rt S Sc σ0 m0 fr) {a : BitVec 64} (ha : scratchRet m0 S a) : ¬Unm m0 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hlo := rsp_sub (x := rspOf m0) hS0
  unfold scratchRet at ha
  rw [inRange_iff (by omega), hlo] at ha
  obtain ⟨hm, -⟩ := stack_ok h.rt (a := a) (by omega) (by omega)
  intro hu
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

/-- A held block live at `σ1` other than `blk` is apart from `free`'s footprint on `blk`. -/
theorem held_not_rc (h : Hyp rt S Sc σ0 m0 fr) {σ1 : RtState} {d1 : MachineData} (hla : LiveApart σ1 d1.dmem)
    (hrsp : rspOf d1 = base m0) {blk c : BitVec 64 × Nat} (hblk : blk ∈ σ1.live) (hc : c ∈ σ1.live)
    (hne : c ≠ blk) (hcH : Held m0 fr c) {j : Nat} (hj : j < c.2) :
    ¬FreeRc σ1 Sc d1 blk (c.1 + BitVec.ofNat 64 j) := by
  rintro (h' | h' | h' | h')
  · exact hla.1 c hc j hj h'
  · have hs := scratchRet_callee h.rt h.hS hrsp (scratch_ret' h')
    rcases hcH _ (inRange_add hj) with hu | hf
    · exact not_unm_stack h hs hu
    · exact h.frStack _ hs hf
  · exact live_apart_ne hla hblk hc (Ne.symm hne) hj h'
  · have := (hla.2.2 c hc).1 j hj
    rw [Option.isNone_iff_eq_none.mp h'] at this
    cases this

/-- A block live at the entry and not in `fr` is not a held block. -/
theorem held_not_live0 (h : Hyp rt S Sc σ0 m0 fr) {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hbf : b ∉ fr)
    (hH : Held m0 fr b) : False := by
  have hla0 : LiveApart σ0 m0.dmem := h.rt.2.2.1
  have h0 : 0 < b.2 := ((hla0.2.2 b hb).2.2.2.2.1)
  rcases hH _ (inRange_add h0) with hu | ⟨c, hc, hin⟩
  · have := (hla0.2.2 b hb).1 0 h0
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact live_apart_ne hla0 (h.frLive c hc) hb (fun e ↦ hbf (e ▸ hc)) h0 hin

/-- **`free`'s effect at a call leaf** on the held live block `blk`: `B` under `σ` after it, with `GP … Q'`. -/
theorem free_eff (h : Hyp rt S Sc σ0 m0 fr) {A B : Cut2}
    {Q Q' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)} {σ : List (Nat × Sym)} {p : Nat} {blk : BitVec 64 × Nat}
    {σ1 : RtState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (GP rt σ0 m0 fr Q) g st)
    (hrt : RtAt rt σ0 m0 fr σ1 st.data) (hkl : ∀ b ∈ σ0.live, b ∉ fr → b ∈ σ1.live)
    (hblk : blk ∈ σ1.live) (hblkH : Held m0 fr blk)
    (hAreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) ∨
        ∃ c ∈ σ1.live, c ≠ blk ∧ Held m0 fr c ∧ ∃ j < c.2, b + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 j)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = base m0)
    (hwl : writesWithin S' lim = true)
    (hlim : LimOk σ0 S m0 fr (A.envAt k g st.data) lim)
    (hp : B.rs.length ≤ p) (hal : B.aliases = [])
    (hbd : ∀ d2 : MachineData, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hcov : (A.dirty ++ lim ++ []).all (covered σ (exOf [] []) A B) = true)
    (hQ' : ∀ (σ' : RtState) (d2 : MachineData), σ'.live = σ1.live.erase blk → RtAt rt σ0 m0 fr σ' d2 →
      SameOutside st.data.dmem d2.dmem (fun a ↦ InLim (A.envAt k g st.data) lim a ∨ FreeRc σ1 Sc st1.data blk a) →
      Q' σ' (gC σ [] [] (A.envAt k g st.data) d2) d2)
    (st2 : MachineState)
    (hpost : FreePost rt Sc σ1 blk.2 st1.data st2.data ∧ st2.data.df = false) (hrdi : reg st1.data .rdi = blk.1) :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 fr) m0 B (gC σ [] [] (A.envAt k g st.data) st2.data) p []
        (FreeRc σ1 Sc st1.data blk) st1.data st2.data ∧
      (∀ c ∈ ([] : List (Nat × Nat × Nat)), ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data).base c.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data (Out σ0 S m0 fr) B (gC σ [] [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ NoH g a →
        InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          NoH (gC σ [] [] (A.envAt k g st.data) st2.data) a ∨ Out σ0 S m0 fr a ∨ Unm m0 a) ∧
      GP rt σ0 m0 fr Q' (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data := by
  obtain ⟨hdf, hhole, -⟩ := hA.p
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ not_ent hf (hlim a ha).1) (fun l hl i hi ha ↦ (hlim _ ha).2 l hl i hi rfl)
  have hla1 := hrt1.2.1
  have hlm := hla1.2.2 blk hblk
  have hRc : ∀ a, FreeRc σ1 Sc st1.data blk a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a h' ↦ by
    rcases h' with h' | h' | h' | h'
    · rcases hrt1.2.2.2 a h' with h'' | h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inl (scratch_out h.rt h.hS hrsp h')
    · rcases hblkH a h' with h'' | h''
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inr (unm_of_kept hk01 h')
  have hnotRc : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬FreeRc σ1 Sc st1.data blk (b + BitVec.ofNat 64 i) := fun r b n hr i hi hrc ↦ by
    rcases hAreg r b n hr i hi with he | ⟨c, hc, hne, hcH, j, hj, hcj⟩
    · rcases hRc _ hrc with h' | h'
      · exact he.2 h'
      · exact not_ent (.inr (.inl h')) he
    · rw [hcj] at hrc
      exact held_not_rc h hla1 hrsp hblk hc hne hcH hj hrc
  obtain ⟨⟨σ', hcase, hhk⟩, hdf2⟩ := hpost
  rw [hrdi] at hcase
  obtain ⟨hpost, hlv⟩ : RtPost rt Sc σ1 σ' (InRange blk.1 blk.2) st1.data st2.data ∧
      σ'.live = σ1.live.erase blk := by
    rcases hcase with ⟨h0, -⟩ | ⟨-, h', hl⟩
    · exact absurd h0 hlm.2.2.1
    · exact ⟨h', hl⟩
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (FreeRc σ1 Sc st1.data blk) :=
    hpost.2.2.2.1.mono fun _ h' ↦ h'
  refine ⟨⟨hso2.mono fun a h' ↦ .inr (.inl h'), hRc, hnotRc, hpost.1.2, hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none hp, (fun q hq ↦ by rw [hal] at hq; cases hq),
    hbd st2.data,
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov (h'.elim id False.elim)), hdf2, ?_, σ', ?_, ?_, ?_⟩
  · refine hhole.trans ((HoleKept.of_sameOutside hso1 fun a ha ↦ ?_).trans hhk)
    exact hA.kept _ (hlim a ha).1.1
  · refine ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩
    rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
    · exact hrt1.2.2.2 a h'
    · exact .inr (.inl (unm_of_kept hk01 h'))
    · rcases hblkH a h' with h'' | h''
      · exact .inr (.inl h'')
      · exact .inr (.inr h'')
  · intro b hb hbf
    rw [hlv]
    refine (List.mem_erase_of_ne fun e ↦ ?_).mpr (hkl b hb hbf)
    exact held_not_live0 h hb hbf (e ▸ hblkH)
  · refine hQ' σ' st2.data hlv ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩
      ((hso1.trans hso2).mono fun a h' ↦ h')
    rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
    · exact hrt1.2.2.2 a h'
    · exact .inr (.inl (unm_of_kept hk01 h'))
    · rcases hblkH a h' with h'' | h''
      · exact .inr (.inl h'')
      · exact .inr (.inr h'')

/-- The precondition of `free` on a held live block, at a call leaf entered at the frame's base. -/
theorem free_pre (h : Hyp rt S Sc σ0 m0 fr) {A : Cut2} {Q : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    {blk : BitVec 64 × Nat} {σ1 : RtState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (GP rt σ0 m0 fr Q) g st)
    (hrt : RtAt rt σ0 m0 fr σ1 st.data) (hblk : blk ∈ σ1.live)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = base m0)
    (hwl : writesWithin S' lim = true)
    (hlim : LimOk σ0 S m0 fr (A.envAt k g st.data) lim)
    (hrdi : reg st1.data .rdi = blk.1) :
    FreePre rt Sc σ1 blk.2 st1.data ∧ st1.data.df = false := by
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ not_ent hf (hlim a ha).1) (fun l hl i hi ha ↦ (hlim _ ha).2 l hl i hi rfl)
  have hlm := hrt1.2.1.2.2 blk hblk
  exact ⟨⟨rtpre_callee h.rt h.hS h.frStack hrsp hk01 hrt1, .inr ⟨by rw [hrdi]; exact hblk,
    by rw [hrdi]; exact hlm.1, by rw [hrdi]; exact hlm.2.1⟩⟩, hm.df.trans hA.p.1⟩

/-- **A walk's direct call of `free` on a held live block** (`callq free@PLT`): `GP … Q'` at the cut `B` after it. -/
theorem free_step (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) {A B : Cut2}
    {Q Q' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)} {σ : List (Nat × Sym)} {p : Nat} {blk : BitVec 64 × Nat}
    {σ1 : RtState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (GP rt σ0 m0 fr Q) g st)
    (hrt : RtAt rt σ0 m0 fr σ1 st.data) (hkl : ∀ b ∈ σ0.live, b ∉ fr → b ∈ σ1.live)
    (hblk : blk ∈ σ1.live) (hblkH : Held m0 fr blk)
    (hAreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) ∨
        ∃ c ∈ σ1.live, c ≠ blk ∧ Held m0 fr c ∧ ∃ j < c.2, b + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 j)
    (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hrsp : rspOf st1.data = base m0) (hrdi : reg st1.data .rdi = blk.1)
    (hwl : writesWithin S' lim = true)
    (hlim : LimOk σ0 S m0 fr (A.envAt k g st.data) lim)
    (hok : callOk2 σ [] [] A B p S' lim [] [] = true) (hp : B.rs.length ≤ p)
    (hal : B.aliases = [])
    (hbd : ∀ d2 : MachineData, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hcov : (A.dirty ++ lim ++ []).all (covered σ (exOf [] []) A B) = true)
    (hQ' : ∀ (σ' : RtState) (d2 : MachineData), σ'.live = σ1.live.erase blk → RtAt rt σ0 m0 fr σ' d2 →
      SameOutside st.data.dmem d2.dmem (fun a ↦ InLim (A.envAt k g st.data) lim a ∨ FreeRc σ1 Sc st1.data blk a) →
      Q' σ' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH B
      (GP rt σ0 m0 fr Q') g' st2) st1 :=
  Eventually.mono (At2.call hA hm hpc (hfree σ1 blk.2)
    (free_pre h hA hrt hblk hm hrsp hwl hlim hrdi) rfl (H' := NoH) (res := []) (resM := []) (clim := [])
    (cp := []) hok fun st2 hq ↦ free_eff h hA hrt hkl hblk hblkH hAreg hm hrsp hwl hlim hp hal hbd hcov hQ' st2
      hq hrdi) fun _ h' ↦ ⟨_, h'⟩

/-- **A walk's call of `free` through a register** (`callq *%rbx`, the register `free`'s address) on a held live
block: `GP … Q'` at the cut `B` after it. -/
theorem free_stepAt (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc) {A B : Cut2}
    {Q Q' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)} {σ : List (Nat × Sym)} {p : Nat} {blk : BitVec 64 × Nat}
    {σ1 : RtState} {t : Sym}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (GP rt σ0 m0 fr Q) g st)
    (hrt : RtAt rt σ0 m0 fr σ1 st.data) (hkl : ∀ b ∈ σ0.live, b ∉ fr → b ∈ σ1.live)
    (hblk : blk ∈ σ1.live) (hblkH : Held m0 fr blk)
    (hAreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) ∨
        ∃ c ∈ σ1.live, c ≠ blk ∧ Held m0 fr c ∧ ∃ j < c.2, b + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 j)
    (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt t B.i))
    (ht : Int64.ofBitVec (t.eval (A.envAt k g st.data)) = Kraken.Labels.label! "free")
    (hrsp : rspOf st1.data = base m0) (hrdi : reg st1.data .rdi = blk.1)
    (hwl : writesWithin S' lim = true)
    (hlim : LimOk σ0 S m0 fr (A.envAt k g st.data) lim)
    (hok : callOk2 σ [] [] A B p S' lim [] [] = true) (hp : B.rs.length ≤ p)
    (hal : B.aliases = [])
    (hbd : ∀ d2 : MachineData, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hcov : (A.dirty ++ lim ++ []).all (covered σ (exOf [] []) A B) = true)
    (hQ' : ∀ (σ' : RtState) (d2 : MachineData), σ'.live = σ1.live.erase blk → RtAt rt σ0 m0 fr σ' d2 →
      SameOutside st.data.dmem d2.dmem (fun a ↦ InLim (A.envAt k g st.data) lim a ∨ FreeRc σ1 Sc st1.data blk a) →
      Q' σ' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH B
      (GP rt σ0 m0 fr Q') g' st2) st1 :=
  Eventually.mono (At2.callAt hA hm hpc ht (hfree σ1 blk.2)
    (free_pre h hA hrt hblk hm hrsp hwl hlim hrdi) rfl (H' := NoH) (res := []) (resM := []) (clim := [])
    (cp := []) hok fun st2 hq ↦ free_eff h hA hrt hkl hblk hblkH hAreg hm hrsp hwl hlim hp hal hbd hcov hQ' st2
      hq hrdi) fun _ h' ↦ ⟨_, h'⟩

/-- **A walk's leaf at a cut** that writes only frame bytes (`lim`): `GP … Q'` at `B`, `B`'s regions inherited (none
new), given that `Q'` follows from `Q` across the leaf's writes. -/
theorem edge_step {A B : Cut2}
    {Q Q' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)} {σ : List (Nat × Sym)} {p : Nat}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH A (GP rt σ0 m0 fr Q) g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B p S' lim = true) (hp : B.rs.length ≤ p) (hal : B.aliases = [])
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hwl : writesWithin S' lim = true)
    (hlim : LimOk σ0 S m0 fr (A.envAt k g st.data) lim)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hQ' : ∀ σ1 : RtState, RtAt rt σ0 m0 fr σ1 st'.data → Q σ1 g st.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) →
      Q' σ1 (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 frameSize (Out σ0 S m0 fr) NoH B (GP rt σ0 m0 fr Q') (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hdf, hhole, σ1, hrt, hkl, hQ⟩ := hA.p
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hrt1 : RtAt rt σ0 m0 fr σ1 st'.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ not_ent hf (hlim a ha).1) (fun l hl i hi ha ↦ (hlim _ ha).2 l hl i hi rfl)
  refine hA.next hm hpc hok (fresh2_none hp) (fun q hq ↦ by rw [hal] at hq; cases hq) hbd
    (fun a h' ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h'.elim id False.elim)))
    ⟨hm.df.trans hdf, hhole.trans (HoleKept.of_sameOutside hso1 fun a ha ↦ ?_), σ1, hrt1, hkl,
      hQ' σ1 hrt1 hQ hso1⟩
  exact hA.kept _ (hlim a ha).1.1

end

/-! ## The frame's alignment facts -/

section
variable [Kraken.Labels]

/-- `x &&& 15`, in numbers, is `x % 16`. -/
theorem toNat_and15 (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 (16 - 1))).toNat = x.toNat % 16 := by
  have e : BinOp.apply .and .W64 x (BitVec.ofNat 64 (16 - 1)) = x &&& BitVec.ofNat 64 (16 - 1) := by
    simp [BinOp.apply, ext, low, Width.bits]
  rw [e, BitVec.toNat_and, BitVec.toNat_ofNat, show (16 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- **Offset `o` of region `r` is 16-byte aligned** (`alignFactAt r o 16`) when the base plus `o` is a multiple of
`16`, not wrapping. -/
theorem alignAt_ok {env : Env} {r o : Nat} {b : BitVec 64} (hb : env.base r = b) (hnw : b.toNat + o < 2 ^ 64)
    (ha : (b.toNat + o) % 16 = 0) : ((alignFactAt r o 16).1.eval env).toNat < (alignFactAt r o 16).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 ((o : Nat) : Int)) (BitVec.ofNat 64 (16 - 1))).toNat < 1
  rw [toNat_and15, hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ hnw]
  clear hnw
  omega

/-- **The frame's alignment facts** (`frameAlign`): region `0` the frame, at a base `8` modulo `16` with `2952` bytes
not wrapping; region `8` `.LCPI325_8`, 16-byte aligned. -/
theorem frameAlign_ok {env : Env} {b : BitVec 64} (h0 : env.base 0 = b) (h8 : env.base 8 = labAddr ".LCPI325_8")
    (hnw : b.toNat + 2952 ≤ 2 ^ 64) (hb16 : b.toNat % 16 = 8) (hl : (labAddr ".LCPI325_8").toNat % 16 = 0) :
    ∀ q ∈ frameAlign, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [frameAlign, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨j, hj, rfl⟩
  · exact alignAt_ok (r := 8) (o := 0) h8 (by rw [Nat.add_zero]; exact (labAddr ".LCPI325_8").isLt)
      (by rw [Nat.add_zero]; exact hl)
  · exact alignAt_ok (r := 0) (o := 16 * j + 8) h0
      (Nat.lt_of_lt_of_le (by omega : b.toNat + (16 * j + 8) < b.toNat + 2952) hnw) (by clear hnw; omega)

end

end

end ProverAsm.Prove.Exec.G6
