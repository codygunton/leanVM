module

public import ProverX64V3Clmul.Shim.ProveExec.G0.Run
public import ProverAsm.Model.End.Entry
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `cpu::prove_execution`'s entry (B2.7, G0)

From the entry, `g0_entry`: with no unconstrained read the walk reaches the `layout_of` fragment's start (`c69`,
`P69`: the runtime as at the entry, the hole left alone, memory changed only in the frame); else the result is
`Err(UnconstrainedReads)` (`ResW`: the tag, the reads' `Vec` moved into it) and the drop tail runs to the return
(`TailEnd`), the reads' buffer not freed (moved).
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept cZero_spec)
open ProverAsm.Bus.X64.LayoutTables (wrote_spec usize_leaf copy_same untouched_same)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The result's first words** `ws`. -/
def ResW (m0 : MachineData) (ws : List Nat) (d : DataMem) : Prop :=
  ∀ j (h : j < ws.length), fieldOf d (reg m0 .rdi) j = ws[j]

/-- `UnconstrainedReads`' tag, `2^63 + 2`. -/
abbrev urTag : Nat := 9223372036854775810

/-- **The facts at the `layout_of` fragment's start** (69): no unconstrained read, DF clear, the hole left alone,
the runtime as at the entry, memory changed only in the frame below the return address. -/
def P69 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 20 = 0#64 ∧ d.df = false ∧ HoleKept m0 d ∧ RtAt rt σ0 m0 fr σ0 d ∧
    SameOutside m0.dmem d.dmem (InRange (base m0) frameSize)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- `ResW` reads only the result's first words, the function's bytes off the frame. -/
theorem resW_framed (h : Hyp rt S Sc σ0 m0 fr) {ws : List Nat} (hws : ws.length ≤ 37) :
    Framed σ0 S m0 fr (ResW m0 ws) := by
  intro d d' hd hag j hj
  rw [← hd j hj]
  unfold fieldOf
  refine wordOf_congr fun t ht ↦ ?_
  have hrdi : (reg m0 .rdi, 296) ∈ objs m0 := List.mem_cons_self ..
  obtain ⟨hnw, hent⟩ := h.obj_ent hrdi
  have hi : 8 * j + t < 296 := by omega
  rw [addr_add]
  refine hag _ (hent _ hi) fun hin ↦ ?_
  have hap := (h.frame_facts).2
  simp only [frameRs, List.pairwise_cons] at hap
  have hfnw := ((h.frame_facts).1 _ (List.mem_cons_self ..)).1
  exact not_both_of_apart (hap.1 _ (List.mem_cons_self ..)) hfnw hnw hin (inRange_add hi)

/-- The entry's bytes the walk writes: the frame's or the result's first 32. -/
theorem entry_lim_ent (h : Hyp rt S Sc σ0 m0 fr) {env : Env} (he : env.regions = frameRs m0) {a : BitVec 64}
    (ha : InLim env dRes a) : Ent σ0 S m0 fr a ∧ (scratchRet m0 S a ∨ InRange (reg m0 .rdi) 32 a) := by
  have hff := h.frame_facts.1
  have hnw0 := (hff _ (List.mem_cons_self ..)).1
  have hnw1 := (hff (reg m0 .rdi, 296) (by simp [frameRs])).1
  rcases inLim_dRes (ex := []) (by rw [he, List.append_nil]) hnw0 hnw1 ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange ha
    exact ⟨ent_frame h.rt h.hS0 h.frStack (by omega), .inl (scratchRet_frame h.rt h.hS0 (by omega))⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange ha
    exact ⟨(h.obj_ent (List.mem_cons_self ..)).2 i (by omega), .inr (inRange_add hi)⟩

variable {pl : Plan} {tr : List (BitVec 64 × Nat)}

/-- **An edge from the entry** writing only `dRes`: the drop tail's facts at `B`. -/
theorem entry_edge (h : Hyp rt S Sc σ0 m0 fr) (hdf0 : m0.df = false) {B : Cut2} {F : List (BitVec 64 × Nat)}
    {R : DataMem → Prop} {Gh : (Nat → BitVec 64) → Prop} {rem : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState} {S' : SState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH entry P (g0 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (entry.envAt k (g0 m0) m0) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [(20, urLen)] entry B 5 S' limE = true) (hp5 : B.rs.length ≤ 5) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hcov : (entry.dirty ++ limE).all (covered [(20, urLen)] [] entry B) = true)
    (hR : R st'.data.dmem) (hGh : Gh (gOf [(20, urLen)] (entry.envAt k (g0 m0) m0)))
    (hrem : ∀ b ∈ rem (gOf [(20, urLen)] (entry.envAt k (g0 m0) m0)), b ∈ fr) :
    At2 k m0 frameSize (Out σ0 S m0 fr) NoH B (TailP rt σ0 m0 fr F R Gh rem)
      (gOf [(20, urLen)] (entry.envAt k (g0 m0) m0)) st' := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hso : SameOutside m0.dmem st'.data.dmem (InLim (entry.envAt k (g0 m0) m0) limE) :=
    hm.sameOutside_within hA.wf (ProverAsm.Bus.X64.LayoutTables.edgeOk2_within hok)
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt0 : RtAt rt σ0 m0 fr σ0 m0 := rtAt_entry h.rt
  refine hA.next hm hpc hok (fresh2_none hp5) (fun q hq ↦ by rw [hal] at hq; cases hq)
    (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a h' ↦ h'.elim (fun h'' ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov h'')) .inr)
    ⟨hGh, hm.df.trans hdf0, HoleKept.of_sameOutside hso fun a ha ↦ (entry_lim_ent h he ha).1.1,
      hR, σ0, hrt0.frame hso hk (fun a ha hf ↦ not_ent hf (entry_lim_ent h he ha).1)
        (fun l hl i hi ha ↦ ?_), fun b hb _ ↦ hb, fun b hb ↦ hb, fun b hb ↦ ⟨h.frLive b (hrem b hb), fun i hi ↦ ?_⟩⟩
  · rcases (entry_lim_ent h he ha).2 with hs | hs
    · exact h.rt.2.2.2.2.2 l hl i hi hs
    · exact h.got _ (List.mem_cons_self ..) l hl i hi
        (by show ((_ : BitVec 64) - reg m0 .rdi).toNat < 296; unfold InRange at hs; omega)
  · refine hso _ fun ha ↦ ?_
    have hbf := hrem b hb
    rcases (entry_lim_ent h he ha).2 with hs | hs
    · exact h.frStack _ hs ⟨b, hbf, inRange_add hi⟩
    · exact h.frObjs _ ⟨b, hbf, inRange_add hi⟩ ⟨_, List.mem_cons_self ..,
        by show ((_ : BitVec 64) - reg m0 .rdi).toNat < 296; unfold InRange at hs; omega⟩

/-- The entry's environment's region `r` of `frameRs`. -/
theorem entry_reg {r : Nat} {q : BitVec 64 × Nat} (hq : (frameRs m0)[r]? = some q) :
    (entry.envAt k (g0 m0) m0).regions[r]? = some q := by
  rw [show (entry.envAt k (g0 m0) m0).regions = frameRs m0 from entry_regions m0]
  exact hq

/-- A load of a `usize` of the run at the entry. -/
theorem entry_run_load {o v : Nat} (hu : UsizeAt m0.dmem (off (reg m0 .rdx) o) v) :
    (Sym.load 2 o 8).eval (entry.envAt k (g0 m0) m0) = BitVec.ofNat 64 v :=
  load_usize (entry_reg frameRs_get2) hu

/-- A load of a `usize` of `keccak_blocks`' `Vec` at the entry. -/
theorem entry_vec_load {o v : Nat} (hu : UsizeAt m0.dmem (off (reg m0 .rcx) o) v) :
    (Sym.load 3 o 8).eval (entry.envAt k (g0 m0) m0) = BitVec.ofNat 64 v :=
  load_usize (entry_reg frameRs_get3) hu

/-- **The result after the entry's walk to the drop tail**: `UnconstrainedReads`, the reads' `Vec` moved. -/
theorem entry_resW (h : Hyp rt S Sc σ0 m0 fr) (hpl : PlanAt m0 pl tr) {st' : MachineState}
    (hm : Match (entry.envAt k (g0 m0) m0) wEntry.S1 st'.data) :
    ResW m0 [urTag, pl.ucap, pl.ubuf.toNat] st'.data.dmem := by
  have hb1 := entry_reg (k := k) (frameRs_get1 (m0 := m0))
  have hb2 := entry_reg (k := k) (frameRs_get2 (m0 := m0))
  have hw0 := usize_leaf hm hb1 (off := 0) (by decide) (wrote_spec entry_writes.1)
  have hrun := (h.obj_ent (q := (reg m0 .rdx, 296)) (by simp [objs]))
  have hmap : Mapped (entry.envAt k (g0 m0) m0).mem0 ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 32) (8 * 3) :=
    fun i hi ↦ by
      rw [Env.base_eq hb2, addr_add]
      exact (hrun.2 (32 + i) (by omega)).1
  have hsame := copy_same hm hb1 (od := 8) (by decide) entry_writes.2.1 hmap
  rw [Env.base_eq hb2] at hsame
  have hmove : ∀ (o v : Nat), o + 8 ≤ 24 → UsizeAt m0.dmem (off (reg m0 .rdx) (32 + o)) v →
      UsizeAt st'.data.dmem (off (reg m0 .rdi) (8 + o)) v := by
    intro o v ho hu
    refine ⟨hu.1, fun i hi ↦ ?_⟩
    have hl : i < 8 := by
      simp only [ProverAsm.Bus.X64.toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map,
        List.length_range] at hi
      exact hi
    have e := hsame (o + i) (by omega)
    have e2 := hu.2 i hi
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at e e2 ⊢
    rw [show 8 + (o + i) = 8 + o + i by omega] at e
    rw [show 32 + (o + i) = 32 + o + i by omega] at e
    exact e.trans e2
  intro j hj
  unfold fieldOf
  match j, hj with
  | 0, _ =>
    show wordOf _ _ 8 = urTag
    rw [ProverAsm.Contract.Layout.wordOf_usizeAt hw0]
    show (BitVec.ofNat 64 urTag).toNat = urTag
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  | 1, _ => exact ProverAsm.Contract.Layout.wordOf_usizeAt (hmove 0 _ (by decide) hpl.ucap)
  | 2, _ => exact ProverAsm.Contract.Layout.wordOf_usizeAt (hmove 8 _ (by decide) hpl.ubuf)

/-- **G0 from the entry**: with no unconstrained read, the `layout_of` fragment's start (`c69`); else the drop
tail to the return, the result `Err(UnconstrainedReads)`. -/
theorem g0_entry (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hdf0 : m0.df = false) (hfree : FreeSpec rt Sc)
    (hdt : DropTraceSpecH rt Sc) (hpl : PlanAt m0 pl tr)
    (hF : ∀ b ∈ Fof pl (BitVec.ofNat 64 pl.ulen) tr, b ∈ fr) (hnd : (Fof pl (BitVec.ofNat 64 pl.ulen) tr).Nodup) :
    Eventually (step1 Host.exe) (fun st ↦
      (pl.ulen ≠ 0 ∧
        TailEnd rt S σ0 m0 fr (Fof pl (BitVec.ofNat 64 pl.ulen) tr) (ResW m0 [urTag, pl.ucap, pl.ubuf.toNat]) st) ∨
      (pl.ulen = 0 ∧ ∃ g, At2 k m0 frameSize (Out σ0 S m0 fr) NoH c69 (P69 rt σ0 m0 fr) g st)) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) h (P := fun _ _ ↦ True) trivial
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hR := resW_framed (ws := [urTag, pl.ucap, pl.ubuf.toNat]) h (by simp)
  have hulen := entry_run_load (k := k) hpl.ulen
  have hg20 : gOf [(20, urLen)] (entry.envAt k (g0 m0) m0) 20 = BitVec.ofNat 64 pl.ulen := hulen
  have hulen0 : (pl.ulen = 0) ↔ BitVec.ofNat 64 pl.ulen = 0#64 := (usize_eq_zero hpl.ulen.1).symm
  have hne : (ProverAsm.Runtime.X64.FinishGrow.cZero urLen).eval (entry.envAt k (g0 m0) m0) = false →
      pl.ulen ≠ 0 := fun h1 h0 ↦ by
    have h2 := cZero_spec h1
    rw [show urLen.eval (entry.envAt k (g0 m0) m0) = _ from hulen] at h2
    exact of_decide_eq_false h2.symm (hulen0.mp h0)
  refine At2.walk hp hA (jt := jt) (cuts := cuts) wEntry ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no unconstrained read: the `layout_of` fragment's start
    have hc1 := cZero_spec (x := urLen) hc.1
    rw [show urLen.eval (entry.envAt k (g0 m0) m0) = _ from hulen] at hc1
    have hu0 : pl.ulen = 0 := hulen0.mpr (of_decide_eq_true hc1.symm)
    have hso : SameOutside m0.dmem st'.data.dmem (InLim (entry.envAt k (g0 m0) m0) [(0, 0, 2944)]) :=
      hm.sameOutside_within hA.wf (ProverAsm.Bus.X64.LayoutTables.edgeOk2_within wEntry_69)
    have hsub : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 2944)] a → InLim (entry.envAt k (g0 m0) m0) dRes a :=
      fun a ⟨q, hq, rest⟩ ↦ ⟨q, by simp only [List.mem_singleton] at hq; subst hq; simp [dRes], rest⟩
    have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨hu0, _, hA.next (B := c69) hm hpc (σ := [(20, urLen)]) (p := 5) (lim := [(0, 0, 2944)])
      wEntry_69 (fresh2_none (by decide)) (fun q hq ↦ by simp [c69, mk] at hq)
      (fun q hq ↦ by simp [c69, mk] at hq)
      (fun a h' ↦ h'.elim (fun h'' ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) entry_cov.2.2 h'')) .inr)
      ⟨hg20.trans (by rw [hu0]), hm.df.trans hdf0,
        HoleKept.of_sameOutside hso fun a ha ↦ (entry_lim_ent h he (hsub a ha)).1.1,
        (rtAt_entry h.rt).frame hso hk (fun a ha hf ↦ not_ent hf (entry_lim_ent h he (hsub a ha)).1)
          (fun l hl i hi ha ↦ ?_), hso.mono fun a ha ↦ ?_⟩⟩)
    · rcases (entry_lim_ent h he (hsub _ ha)).2 with hs | hs
      · exact h.rt.2.2.2.2.2 l hl i hi hs
      · exact h.got _ (List.mem_cons_self ..) l hl i hi
          (by show ((_ : BitVec 64) - reg m0 .rdi).toNat < 296; unfold InRange at hs; omega)
    · obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := ha
      rw [List.mem_singleton] at hq
      subst hq
      have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
      dsimp only at hbq h1 h2
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      have hnw := (h.frame_facts.1 _ (List.mem_cons_self ..)).1
      unfold NoWrap at hnw
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize) (by omega) (by omega)
      exact inRange_add hi
  · -- `keccak_blocks` of capacity `0`: `.LBB325_3`
    have hu0 := hne hc.2.1
    exact .mono (tail_run28 hp h hfree hdt hpl hR hF hnd (entry_edge h hdf0 hA hm hpc wEntry_28 (by decide) rfl rfl
      entry_cov.2.1 (entry_resW h hpl hm) hg20 fun b hb ↦ hF b (rem28_sub b hb))) fun _ h' ↦ .inl ⟨hu0, h'⟩
  · -- `.LBB325_2`
    have hu0 := hne hc.2.1
    have hc1 := cmpEq_spec hc.1
    rw [entry_vec_load (k := k) hpl.kcap] at hc1
    have hk0 : pl.kcap ≠ 0 := fun h0 ↦ by rw [h0] at hc1; simp [Sym.eval] at hc1
    exact .mono (tail_run25 hp h hfree hdt hpl hR hF hnd hk0 (entry_edge h hdf0 hA hm hpc wEntry_25 (by decide) rfl
      rfl entry_cov.1 (entry_resW h hpl hm) hg20 fun b hb ↦ hF b (rem25_sub b hb))) fun _ h' ↦ .inl ⟨hu0, h'⟩

end

end

#guard_axioms g0_entry

end ProverX64V3Clmul.Shim.ProveExec.G0
