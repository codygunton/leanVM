module

public import ProverAsm.Prove.Exec.G0.Run
public import ProverAsm.Prove.Exec.G1e.Cuts
public import ProverX64V3Clmul.DropGlue.ProveExec

/-!
# `cpu::prove_execution`'s `WitnessOutOfRange` exit: the run (B2.7, piece G1e)

At the call of `drop_glue::<Layout>` (112) the facts are `P112`: the drop tail's (`TailP`, with the blocks still to
free `rem25`), and the layout's heap blocks `lb`, handed out since the entry (each byte the runtime's or unmapped
then, off the stack), live, and holding the `Layout` at `2432(%rsp)` (`LayoutIn`). `step112`: the drop gives `lb`
back, and the run reaches 113 with `TailP`; `step113` joins G0's tail at 25 or 28; `g1e_run` to the return.
-/

namespace ProverAsm.Prove.Exec.G1e

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Prove.Exec
open ProverAsm.Prove.Exec.G0
open ProverAsm.Contract.Bus.LayoutDrop (layoutFree layoutReads Within)
open ProverX64V3Clmul.DropGlue (LayoutDropSpec GluePre GluePost)
open ProverAsm.Contract.Layout (DropTraceSpec)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The `Layout`'s address: `2432(%rsp)`, region `0`'s offset `2440`. -/
def layoutAddr (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 2440

/-- **The facts at the call of `drop_glue::<Layout>`** (112): `TailP`'s, with the layout's blocks `lb` live besides
the entry's, handed out since the entry (each byte the runtime's or unmapped at `m0`, off the stack), and the
`Layout` `L` at `2432(%rsp)` in them (`LayoutIn`). -/
def P112 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (fr F : List (BitVec 64 × Nat))
    (R : DataMem → Prop) (u : BitVec 64) (rem : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 20 = u ∧ d.df = false ∧ HoleKept m0 d ∧ R d.dmem ∧ ∃ σ1 lb, RtAt rt σ0 m0 fr σ1 d ∧
    (∀ b ∈ σ0.live, b ∉ F → b ∈ σ1.live) ∧ (∀ b ∈ σ1.live, b ∈ σ0.live ∨ b ∈ lb) ∧
    (∀ b ∈ rem, b ∈ σ1.live ∧
      ∀ i < b.2, d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i)) ∧
    lb.Nodup ∧ (∀ b ∈ lb, b ∈ σ1.live ∧ b ∉ σ0.live ∧ ∀ i < b.2,
      (σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)) ∧
      ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
    ProverAsm.Contract.Bus.Callees.LayoutIn d.dmem (layoutAddr m0) lb L

theorem mem_eraseAll {x : BitVec 64 × Nat} :
    ∀ {ds L : List (BitVec 64 × Nat)}, x ∈ eraseAll ds L → x ∈ L
  | [], _, h => h
  | _ :: ds, _, h => List.mem_of_mem_erase (mem_eraseAll (ds := ds) h)

theorem mem_eraseAll_of {x : BitVec 64 × Nat} :
    ∀ {ds L : List (BitVec 64 × Nat)}, x ∈ L → x ∉ ds → x ∈ eraseAll ds L
  | [], _, hx, _ => hx
  | d :: ds, L, hx, hxd => by
    show x ∈ eraseAll ds (L.erase d)
    exact mem_eraseAll_of (List.mem_erase_of_ne (fun h ↦ hxd (by rw [h]; exact List.mem_cons_self ..)) |>.mpr hx)
      fun h ↦ hxd (List.mem_cons_of_mem _ h)

/-- A block of a list without duplicates, erased with each of `ds` (without duplicates), is gone when it is one of
`ds`. -/
theorem not_mem_eraseAll {x : BitVec 64 × Nat} :
    ∀ {ds L : List (BitVec 64 × Nat)}, L.Nodup → x ∈ ds → x ∉ eraseAll ds L
  | d :: ds, L, hL, hx, h => by
    have h' : x ∈ eraseAll ds (L.erase d) := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (List.Nodup.not_mem_erase hL) (mem_eraseAll h')
    · exact not_mem_eraseAll (hL.erase d) hx h'

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- The live blocks are distinct: pairwise apart, none empty. -/
theorem live_nodup {σ : RtState} {d : DataMem} (hla : LiveApart σ d) : σ.live.Nodup := by
  have hd : σ.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) := hla.2.1
  refine List.Pairwise.imp_of_mem (R := fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ?_ hd
  intro b b' hb _ hap he
  subst he
  have := (hla.2.2 b hb).2.2.2.2.1
  unfold Apart at hap
  omega

variable {pl : Plan} {u : BitVec 64} {tr : List (BitVec 64 × Nat)} {R : DataMem → Prop}
  {L : ProverAsm.Model.Layout.LayoutRs}

theorem rem25_sub {g : Nat → BitVec 64} : ∀ b ∈ rem25 pl u tr g, b ∈ Fof pl u tr := fun b hb ↦ by
  unfold rem25 rem28 at hb
  unfold Fof
  simp only [List.mem_append] at hb ⊢
  tauto

/-- **The call of `drop_glue::<Layout>`** (112): the layout's blocks given back, 113 with `TailP`. -/
theorem step112 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hdl : LayoutDropSpec rt Sc)
    (hR : Framed σ0 S m0 fr R) (hF : ∀ b ∈ Fof pl u tr, b ∈ fr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c112
      (P112 rt S σ0 m0 fr (Fof pl u tr) R u (rem25 pl u tr g) L) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c113
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem25 pl u tr)) g' st2) st := by
  obtain ⟨hg20, hdf, hhole, hRd, σ1, lb, hrt, hkl, hsub, hrem, hlbnd, hlb, hlin⟩ := hA.p
  have he : (c112.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he0 : (c112.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w112 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp := rsp_base he0 hm w112_rdi.2
  have hrdi : reg st1.data .rdi = layoutAddr m0 := by
    refine (hm.regs .rdi _ w112_rdi.1).trans ?_
    show (c112.envAt k g st.data).base 0 + BitVec.ofInt 64 2440 = _
    rw [Env.base_eq he0]
    rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf w112_wl.1
  have hfr0 : ∀ a, InLim (c112.envAt k g st.data) [(0, 0, 8)] a →
      ∃ i < frameSize + 8, a = base m0 + BitVec.ofNat 64 i := fun a ha ↦ inLim_frame0 h he0 (by decide) ha
  have hfent : ∀ i < frameSize + 8, Ent σ0 S m0 fr (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame h.rt h.hS0 h.frStack hi
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ by obtain ⟨i, hi, rfl⟩ := hfr0 a ha; exact not_ent hf (hfent i hi))
    (fun l hl i hi ha ↦ by
      obtain ⟨j, hj, he⟩ := hfr0 _ ha
      exact h.rt.2.2.2.2.2 l hl i hi (he ▸ scratchRet_frame h.rt h.hS0 hj))
  have hla1 := hrt1.2.1
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hfs : frameSize = 2944 := rfl
  have hbt := base_toNat (m0 := m0) (by have := h.hS0; omega)
  have hnw0 : (base m0).toNat + (frameSize + 8) ≤ 2 ^ 64 := (h.frame_facts.1 _ (List.mem_cons_self ..)).1
  have hScS : Sc + frameSize ≤ S := h.hS
  -- the leaf writes only the return slot, the frame's first 8 bytes
  have hkeep1 : ∀ a, ¬((base m0).toNat ≤ a.toNat ∧ a.toNat < (base m0).toNat + 8) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ hso1 a fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    rw [he0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ha ⟨by simpa using h1, h2⟩
  have hkeepF : ∀ a, (∀ i < frameSize + 8, a ≠ base m0 + BitVec.ofNat 64 i) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ hkeep1 a fun ⟨h1, h2⟩ ↦ by
    obtain ⟨i, hi, e⟩ := addr_of_range (b := base m0) (a := a) (n := 8) h1 h2
    exact ha i (by omega) e
  -- the layout's blocks: none of the frame's bytes
  have hlbfr : ∀ b ∈ lb, ∀ j < b.2, ∀ i < frameSize + 8, b.1 + BitVec.ofNat 64 j ≠ base m0 + BitVec.ofNat 64 i :=
    fun b hb j hj i hi e ↦ ((hlb b hb).2.2 j hj).2 (e ▸ scratchRet_frame h.rt h.hS0 hi)
  have hlay : ∀ j < 208, (layoutAddr m0 + BitVec.ofNat 64 j).toNat = (base m0).toNat + 2440 + j := fun j hj ↦ by
    unfold layoutAddr
    rw [addr_add, toNat_add_ofNat _ _ (by rw [hfs] at hnw0; omega)]
    omega
  have hlin1 : ProverAsm.Contract.Bus.Callees.LayoutIn st1.data.dmem (layoutAddr m0) lb L := by
    intro d' hd'
    refine hlin d' fun p hp ↦ (hd' p hp).trans ?_
    rcases hp with hp | ⟨b, hb, hp⟩
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact hkeep1 _ fun ⟨_, h2⟩ ↦ by rw [hlay j hj] at h2; omega
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact hkeepF _ fun i hi ↦ hlbfr b hb j hj i hi
  obtain ⟨hLat, hfree, hreads⟩ := hlin1 st1.data.dmem fun _ _ ↦ rfl
  have hlbl : ∀ b ∈ lb, b ∈ σ1.live := fun b hb ↦ (hlb b hb).1
  -- the `Layout`'s 88 bytes the drop reads: the function's, off the callee's stack
  have hent88 : ∀ j < 88, Ent σ0 S m0 fr (layoutAddr m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    unfold layoutAddr
    rw [addr_add]
    exact hfent _ (by rw [hfs]; omega)
  have hnw88 : NoWrap (layoutAddr m0) 88 := by
    unfold NoWrap
    have := hlay 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    omega
  have hPc : ProverAsm.Contract.Bus.Callees.LayoutAt st1.data.dmem (reg st1.data .rdi) L ∧
      GluePre rt Sc σ1 [(reg st1.data .rdi, 88)] (layoutFree L st1.data.dmem (reg st1.data .rdi))
        (layoutReads L st1.data.dmem (reg st1.data .rdi)) lb st1.data := by
    rw [hrdi]
    refine ⟨hLat, rtpre_callee h.rt h.hS h.frStack hrsp hk01 hrt1, hm.df.trans hdf, ?_, ?_, hfree, hlbnd,
      fun b hb ↦ ⟨hlbl b hb, (hla1.2.2 b (hlbl b hb)).2.2.2.2.1⟩, fun b hb i hi ↦ ⟨?_, ?_⟩, hreads⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨fun j hj ↦ hk01 _ (hent88 j hj).1, hnw88, fun j hj ↦ ⟨fun ho ↦ ?_, fun hs ↦ ?_⟩⟩
      · rcases hrt1.2.2.2 _ ho with h' | h' | h'
        · exact not_ent (.inl h') (hent88 j hj)
        · exact not_ent (.inr (.inl h')) (hent88 j hj)
        · exact not_ent (.inr (.inr h')) (hent88 j hj)
      · unfold scratchRet at hs
        rw [hrsp] at hs
        have hb' : (base m0 - BitVec.ofNat 64 Sc).toNat = (base m0).toNat - Sc := rsp_sub (by omega)
        rw [inRange_iff (by rw [hb']; omega), hb', hlay j (by omega)] at hs
        omega
    · intro q hq l hl i hi hin
      simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
      exact h.rt.2.2.2.2.2 l hl i hi (by
        rw [e]
        unfold layoutAddr
        rw [addr_add]
        exact scratchRet_frame h.rt h.hS0 (by rw [hfs]; omega))
    · intro q hq hin
      simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
      refine hlbfr b hb i hi (2440 + j) (by rw [hfs]; omega) ?_
      rw [e]
      unfold layoutAddr
      rw [addr_add]
    · intro hs
      exact ((hlb b hb).2.2 i hi).2 (scratchRet_callee h.rt h.hS hrsp hs)
  -- the gift: the layout's blocks, the runtime's or unmapped at the entry
  have hlbOut : ∀ a, InBlocks lb a → σ0.own a ∨ Unm m0 a := fun a ⟨b, hb, ha⟩ ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange ha
    exact ((hlb b hb).2.2 j hj).1
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨ InBlocks lb a ∨
    (st1.data.dmem.get? a).isNone
  have hRc : ∀ a, Rc a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a h' ↦ by
    rcases h' with h' | h' | h' | h'
    · rcases hrt1.2.2.2 a h' with h'' | h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inl (scratch_out h.rt h.hS hrsp h')
    · exact (hlbOut a h').imp_left .inl
    · exact .inr (unm_of_kept hk01 h')
  refine Eventually.mono (At2.call hA hm hpc (hdl L σ1 lb) hPc rfl (B := c113) (H' := NoH)
    (P' := TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem25 pl u tr)) (σ := []) (res := []) (resM := []) (p := 5)
    (lim := [(0, 0, 8)]) (clim := []) (cp := []) (Rc := Rc) w112_ok ?_) fun st2 h' ↦ ⟨_, h'⟩
  rintro st2 ⟨⟨σ', hpost, hlv, hdf2⟩, hhk⟩
  have hnd1 := live_nodup hla1
  refine ⟨⟨hpost.2.2.2.1.mono fun a h' ↦ .inr (.inl h'), hRc, fun r b n hr i hi hrc ↦ ?_, hpost.1.2, hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) w112_wl.2 (h'.elim id False.elim)), ?_⟩
  · have hq := (h.regions_ent he hr).2 i hi
    rcases hRc _ hrc with h' | h'
    · exact hq.2 h'
    · exact not_ent (.inr (.inl h')) hq
  -- `TailP` after the call
  have hlbnot : ∀ b ∈ σ0.live, b ∉ lb := fun b hb hbl ↦ (hlb b hbl).2.1 hb
  refine ⟨hg20, hdf2, ?_, ?_, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩,
    fun b hb hbF ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · refine hhole.trans ((HoleKept.of_sameOutside hso1 fun a ha ↦ ?_).trans hhk)
    obtain ⟨i, hi, rfl⟩ := hfr0 a ha
    exact hA.kept _ (hfent i hi).1
  · refine hR st.data.dmem st2.data.dmem hRd fun a hea hnf ↦ ?_
    rw [hpost.2.2.2.1 a fun hw ↦ ?_]
    · refine hso1 a fun hin ↦ ?_
      obtain ⟨i, hi, rfl⟩ := hfr0 a hin
      exact hnf (inRange_add hi)
    rcases hw with hw | hw | hw | hw
    · exact not_ent (hrt1.2.2.2 a hw) hea
    · exact hea.2 (scratch_out h.rt h.hS hrsp hw)
    · rcases hlbOut a hw with h' | h'
      · exact not_ent (.inl h') hea
      · exact not_ent (.inr (.inl h')) hea
    · exact not_ent (.inr (.inl (unm_of_kept hk01 hw))) hea
  · rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
    · exact hrt1.2.2.2 a h'
    · exact .inr (.inl (unm_of_kept hk01 h'))
    · rcases hlbOut a h' with h'' | h''
      · exact .inl h''
      · exact .inr (.inl h'')
  · rw [hlv]
    exact mem_eraseAll_of (hkl b hb hbF) (hlbnot b hb)
  · rw [hlv] at hb
    rcases hsub b (mem_eraseAll hb) with h' | h'
    · exact h'
    · exact absurd hb (not_mem_eraseAll hnd1 h')
  · intro c hc
    obtain ⟨hcl, hcb⟩ := hrem c hc
    have hcF : c ∈ fr := hF c (rem25_sub c hc)
    have hcnl : c ∉ lb := fun hcl' ↦ (hlb c hcl').2.1 (h.frLive c hcF)
    refine ⟨by rw [hlv]; exact mem_eraseAll_of hcl hcnl, fun i hi ↦ ?_⟩
    have hng : ¬InBlocks lb (c.1 + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ ↦
      live_apart_ne hla1 (hlbl b hb) hcl (fun e ↦ hcnl (e ▸ hb)) hi hin
    rw [live_keep_call h hla1 hrsp hpost hcl hcF hi hng, hkeepF _ fun j hj e ↦ h.frStack _
      (by rw [e]; exact scratchRet_frame h.rt h.hS0 hj) ⟨c, hcF, inRange_add hi⟩]
    exact hcb i hi


/-- **After the drop** (113): G0's drop tail, from 25 or 28, to the return. -/
theorem step113 (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc)
    (hdt : DropTraceSpec rt Sc) (hpl : PlanAt m0 pl tr) (hR : Framed σ0 S m0 fr R)
    (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c113
      (TailP rt σ0 m0 fr (Fof pl u tr) R (Gh0 u) (rem25 pl u tr)) g st) :
    Eventually (step1 Host.exe) (TailEnd rt S σ0 m0 fr (Fof pl u tr) R) st := by
  have he : (c113.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : (c113.envAt k g st.data).regions = frameRs m0 ++ [] := by rw [he, List.append_nil]
  have hkcap := vec_load h hA he' (fun q hq ↦ hq) (by decide) hpl.kcap
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w113 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have hc1 := cmpNe_spec hc.1
    rw [hkcap] at hc1
    have hk0 : pl.kcap ≠ 0 := fun h0 ↦ by rw [h0] at hc1; simp [Sym.eval] at hc1
    exact tail_run25 hp h hfree hdt hpl hR hF hnd hk0 (edge_keep (σ := []) (p := 5) hA hR hm hpc w113_edges.1
      (fresh2_none (by decide)) (fun q hq ↦ by simp [c25, mk] at hq) rfl w113_edges.2.2.1 id (fun b hb ↦ hb))
  · exact tail_run28 hp h hfree hdt hpl hR hF hnd (edge_keep (σ := []) (p := 5) hA hR hm hpc w113_edges.2.1
      (fresh2_none (by decide)) (fun q hq ↦ by simp [c28, mk] at hq) rfl w113_edges.2.2.2 id
      (fun b hb ↦ by unfold rem25; exact List.mem_append_right _ hb))

/-- **G1e**: from the call of `drop_glue::<Layout>` (112) to the return (`TailEnd`). -/
theorem g1e_run (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hfree : FreeSpec rt Sc)
    (hdt : DropTraceSpec rt Sc) (hdl : LayoutDropSpec rt Sc) (hpl : PlanAt m0 pl tr) (hR : Framed σ0 S m0 fr R)
    (hF : ∀ b ∈ Fof pl u tr, b ∈ fr) (hnd : (Fof pl u tr).Nodup) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c112
      (P112 rt S σ0 m0 fr (Fof pl u tr) R u (rem25 pl u tr g) L) g st) :
    Eventually (step1 Host.exe) (TailEnd rt S σ0 m0 fr (Fof pl u tr) R) st :=
  Eventually.bind (step112 hp h hdl hR hF hA) fun _ ⟨_, h2⟩ ↦ step113 hp h hfree hdt hpl hR hF hnd h2

end

end

end ProverAsm.Prove.Exec.G1e
