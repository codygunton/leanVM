module

public import ProverX64V3Clmul.Shim.StartK.Steps
public import ProverX64V3Clmul.Shim.StartK.Leaves
public import ProverX64V3Clmul.Shim.StartK.WitnessDrop
public import ProverX64V3Clmul.Shim.StartK.Step
public import ProverX64V3Clmul.Shim.StartK.Witness
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.Cuts

/-!
# `start`'s failures: from the failure cuts to the return

The failure cuts (`Shim/StartK/Cuts.lean`) chain to the return with the status in R15 (ghost `29`):
`errWit` (645) drops the witness and reaches `errMap` (570) through `afterWit` (648); `errMap`
drops the hint map and reaches `errOps` (574); `errOps` frees the instructions' buffer and reaches
`errNames` (193) through `afterOps` (580); `errNames` frees the names' buffer and reaches `ret`
(199, `.LBB19_134`), which writes the status into `res` and returns.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section



/-- After `errOps`' `free` (580): R15 the status; the names' `Vec`'s capacity and buffer. -/
def afterOps : Cut2 := mk 580 [(.r15, .var 29)] [slotW 96 (.var 30), slotW 104 (.var 31)]

/-- After `errWit`'s drop of the witness (648): R15 the status; the names, the instructions, the
hint map. -/
def afterWit : Cut2 := mk 648 [(.r15, .var 29)] (namesW ++ opsW ++ mapW)

/-- The cuts of the failures' walks. -/
def cutsErr : List Nat := [193, 199, 570, 574, 580, 645, 648]

sym_walk wErrNames := run code jt cutsErr errNames.i errNames.S
sym_walk wRetS := run code jt cutsErr retS.i retS.S
sym_walk wErrOps := run code jt cutsErr errOps.i errOps.S
sym_walk wAfterOps := run code jt cutsErr afterOps.i afterOps.S
sym_walk wErrMap := run code jt cutsErr errMap.i errMap.S
sym_walk wErrWit := run code jt cutsErr errWit.i errWit.S
sym_walk wAfterWit := run code jt cutsErr afterWit.i afterWit.S

theorem retS_writes : ∀ i < 8, findWrite 1 i wRetS.S0.mem = some (.lit 18446744073709551615, i) := by
  decide +kernel

theorem retS_writes8 : ∀ i < 4, findWrite 1 (8 + i) wRetS.S0.mem = some (.un .trunc .W32 (.var 29), i) := by
  decide +kernel

section
variable [Host] {c : SC}

/-- **The status's return**: `res` the failure, the run's end. -/
theorem retS_final (h : SHyp c) (hp : Placed code c.k) : Ends c retS (PRet c) := by
  intro g s hA
  refine At2.walk hp hA wRetS ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨o, sv, hlead, hg29, hlt, hb⟩ := hA.p
  have hrs : retS.rs.take 6 = baseRs := rfl
  have hw : writesWithin wRetS.S0 [(1, 0, 12)] = true := by decide +kernel
  obtain ⟨⟨hdf1, ⟨σ', hn1, -, hlf1, hth⟩, -, hhole1, hag1⟩, -, -⟩ :=
    leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  have hb1 : (retS.envAt c.k g s.data).regions[1]? = some (c.res, 296) :=
    base1 (rs_get hrs (by decide)) hA.fixed s.data _
  have hbyte := hm.mem 1 c.res 296 hb1
  have hcons : ProverAsm.Model.Shim.start c.hd c.ct o = .error sv := by
    have := (ProverAsm.Model.Shim.Leads.consumes_fail hlead) []
    rw [List.append_nil] at this
    exact this
  suffices hr : StartRes c o σ' st'.data.dmem from
    exit_final h hA hrs rfl (by decide +kernel) hb.1 hm hpc (lim := [(1, 0, 12)])
      (by decide +kernel) (by decide) hn1 hth (startPost_of h hr)
      (leaves_of h hn1 (liveTab_of h hn1 hlf1 hag1) ⟨fun r hr ↦ hag1.1 r (tabBlocks_static r hr), hag1.2⟩ hhole1 (fun _ hb ↦ absurd hb List.not_mem_nil)
        fun hne ↦ absurd (hr.niche hcons) hne)
  unfold StartRes
  rw [hcons]
  refine ⟨?_, ?_⟩
  · unfold fieldOf
    rw [word_bytes (x := BitVec.ofNat 64 18446744073709551615)]
    · rfl
    · intro i hi
      rw [ProverAsm.Model.End.Repr.addr_add, hbyte _ (by omega)]
      unfold memByte
      rw [show 8 * 0 + i = i by omega, retS_writes i hi]
      rfl
  · unfold fieldOf
    rw [word_low32 (x := (Sym.un .trunc .W32 (.var 29)).eval (retS.envAt c.k g s.data))]
    · show (ext .W32 (low .W32 (g 29))).toNat % 2 ^ 32 = sv
      have h32 : (g 29).toNat < 2 ^ 32 := hg29 ▸ hlt
      simpa only [ext, low, BitVec.toNat_setWidth, Width.bits, Nat.mod_eq_of_lt h32,
        Nat.mod_eq_of_lt (g 29).isLt] using hg29
    · intro i hi
      rw [ProverAsm.Model.End.Repr.addr_add, hbyte _ (by omega)]
      unfold memByte
      rw [show 8 * 1 + i = 8 + i by omega, retS_writes8 i hi]


omit [Host] in
/-- A `Vec`'s block, its capacity not `0`. -/
theorem vecBlock_ne {size : Nat} {cap ptr : BitVec 64} (h : cap ≠ 0#64) :
    vecBlock size cap.toNat ptr.toNat = [(ptr, size * cap.toNat)] := by
  have : cap.toNat ≠ 0 := fun h' ↦ h (BitVec.eq_of_toNat_eq (by simpa using h'))
  simp [vecBlock, this]

omit [Host] in
theorem vecBlock_zero {size : Nat} {cap ptr : BitVec 64} (h : cap = 0#64) :
    vecBlock size cap.toNat ptr.toNat = [] := by
  subst h
  rfl

/-- **`free` of `start`'s block `b`**: the contract's precondition and its `Gives`. -/
theorem free_gives (h : SHyp c) {σ : RtState} {todo : List HeapBlock}
    {m : MachineData} (hn : RtNow c.rc σ m.dmem) (ht : TodoOk c.rc σ todo m.dmem m.dmem)
    (hpre : RtPre c.rt c.S σ m) (hdf : m.df = false) (hrsp : rspOf m = c.base)
    {b : HeapBlock} (hb : b ∈ todo)
    (hrdi : reg m .rdi = b.1) :
    (FreePre c.rt c.S σ b.2 m ∧ m.df = false) ∧ ∀ m', (FreePost c.rt c.S σ b.2 m m' ∧ m'.df = false) →
      m'.df = false ∧ HoleKept m m' ∧ ∃ σ', Gives c σ σ' [b] m m' := by
  obtain ⟨hlb, hfb, -⟩ := ht.2 b hb
  obtain ⟨hmb, hnwb, hne⟩ := hn.2.1.2.2 b hlb
  refine ⟨⟨⟨hpre, .inr ⟨by rw [hrdi]; exact hlb, by rw [hrdi]; exact hmb, by rw [hrdi]; exact hnwb,
    fun i hi hs ↦ by rw [hrdi] at hs; exact scratchRet_not_fresh h hrsp hs (hfb i hi)⟩⟩, hdf⟩,
    fun m' ⟨hp, hd⟩ ↦ ⟨hd, hp.elim fun _ h ↦ h.2, gives_free hrdi hne.1 (live_nodup hn.2.1) hp⟩⟩

/-- **`errNames`**: the names' buffer freed, the status's return. -/
theorem errNames_final (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S) :
    Ends c errNames (PErrNames c) := by
  intro g s hA
  obtain ⟨o, sv, hlead, h29, hlt, hb⟩ := hA.p
  have hrs : errNames.rs.take 6 = baseRs := rfl
  refine At2.walk hp hA wErrNames ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h30 : g 30 = 0#64 := ghost_eq0 hc.1
    rw [vecBlock_zero h30] at hb
    exact retS_final h hp _ s1 (edge_step h hrs hA hb hm hpc (B := retS) (P' := PRet c) (σs := []) (p := 6) (lim := [])
      (by decide +kernel) rfl (by decide +kernel) (fresh2_none (by decide +kernel))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hb1 _ ↦ ⟨o, sv, hlead, h29, hlt, hb1⟩)
  · have h30 : g 30 ≠ 0#64 := ghost_ne0 hc.1
    rw [vecBlock_ne h30] at hb
    have hrdi : reg s1.data .rdi = g 31 := hm.regs .rdi (.var 31) (by decide +kernel)
    refine (give_call h hrs rfl rfl hA hb hm hpc (B := retS) rfl (lim := [(0, 0, 8)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (fun b hb ↦ hb) List.nodup_nil
      (fun _ hb ↦ (List.not_mem_nil hb).elim) (todo' := []) (hfree · _)
      (fun σ hn ht hpre hdf _ hrsp _ ↦ free_gives h hn ht hpre hdf hrsp List.mem_cons_self hrdi)
      fun s2 hb2 _ _ ↦ ⟨o, sv, hlead, h29, hlt, hb2⟩).bind fun s2 h2 ↦ retS_final h hp _ s2 h2

/-- After `errOps`' `free`, the names' buffer to free. -/
theorem afterOps_final (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S) :
    Ends c afterOps (PErrNames c) := by
  intro g s hA
  obtain ⟨o, sv, hlead, h29, hlt, hb⟩ := hA.p
  refine At2.walk hp hA wAfterOps ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact errNames_final h hp hfree _ s1 (edge_step h rfl hA hb hm hpc (B := errNames) (P' := PErrNames c) (σs := []) (p := 6)
    (lim := []) (by decide +kernel) rfl (by decide +kernel) (fresh2_none (by decide +kernel))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 _ ↦ ⟨o, sv, hlead, h29, hlt, hb1⟩)

/-- **`errOps`**: the instructions' buffer freed, then `errNames`. -/
theorem errOps_final (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S) :
    Ends c errOps (PErrOps c) := by
  intro g s hA
  obtain ⟨o, sv, hlead, h29, hlt, hb⟩ := hA.p
  have hrs : errOps.rs.take 6 = baseRs := rfl
  refine At2.walk hp hA wErrOps ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · unfold nameOpBlocks at hb
    have h33 : g 33 = 0#64 := ghost_eq0 hc.1
    rw [vecBlock_zero (size := 48) h33, List.append_nil] at hb
    exact errNames_final h hp hfree _ s1 (edge_step h hrs hA hb hm hpc (B := errNames) (P' := PErrNames c) (σs := []) (p := 6)
      (lim := []) (by decide +kernel) rfl (by decide +kernel) (fresh2_none (by decide +kernel))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hb1 _ ↦ ⟨o, sv, hlead, h29, hlt, hb1⟩)
  · unfold nameOpBlocks at hb
    have h33 : g 33 ≠ 0#64 := ghost_ne0 hc.1
    rw [vecBlock_ne (size := 48) h33] at hb
    have hrdi : reg s1.data .rdi = g 34 := hm.regs .rdi (.var 34) (by decide +kernel)
    have hnd : (vecBlock 16 (g 30).toNat (g 31).toNat ++ [(g 34, 48 * (g 33).toNat)]).Nodup :=
      let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
    refine (give_call h hrs rfl rfl hA hb hm hpc (B := afterOps) rfl (lim := [(0, 0, 8)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun b hb ↦ List.mem_append_right _ hb) (List.Nodup.sublist (List.sublist_append_left _ _) hnd)
      (fun b hb ↦ ⟨List.mem_append_left _ hb, fun hb' ↦
        List.disjoint_of_nodup_append hnd hb hb'⟩) (hfree · _)
      (fun σ hn ht hpre hdf _ hrsp _ ↦ free_gives h hn ht hpre hdf hrsp
        (List.mem_append_right _ List.mem_cons_self) hrdi)
      fun s2 hb2 _ _ ↦ ⟨o, sv, hlead, h29, hlt, hb2⟩).bind fun s2 h2 ↦ afterOps_final h hp hfree _ s2 h2


/-- **The hint map's drop's precondition** at a call leaf of a cut `A` past phase A (writing
`lim`, none of the map's 32 bytes at `608(%rsp)`), RDI the map, its blocks the last of `start`'s
blocks: the contract's precondition and its `Gives`. -/
theorem hintsDrop_pc (h : SHyp c) (hfits : Drop.Hints.hF.P + 8 ≤ c.S) {A : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : AtS c A P g s) {todo : List HeapBlock}
    (hG : ∀ b ∈ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA, b ∈ todo)
    (hndG : (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA).Nodup)
    (hok : HintsTableOk s.data.dmem c.mapA) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true)
    (hmap : ∀ i, 616 ≤ i → i < 648 → ¬ InLim (A.envAt c.k g s.data) lim (c.base + BitVec.ofNat 64 i))
    (hrdi : reg s1.data .rdi = c.mapA) (σ : RtState) (hn : RtNow c.rc σ s1.data.dmem)
    (ht : TodoOk c.rc σ todo s1.data.dmem s1.data.dmem)
    (hpre : RtPre c.rt c.S σ s1.data) (hdf : s1.data.df = false) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem)
    (hrsp : rspOf s1.data = c.base)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) :
    (Drop.Pre Drop.Hints.hF c.rt (hintsDropS c.S) σ (Drop.Hints.objs c.mapA)
        (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) s1.data ∧
      Drop.Hints.HX c.mapA (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) s1.data) ∧
    ∀ m', Drop.Post Drop.Hints.hF c.rt (hintsDropS c.S) σ
        (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) s1.data m' ∧ HoleKept s1.data m' →
      m'.df = false ∧ HoleKept s1.data m' ∧
        ∃ σ', Gives c σ σ' (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) s1.data m' := by
  have hS : hintsDropS c.S + Drop.Hints.hF.P + 8 = c.S := by
    unfold hintsDropS; omega
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  -- The map's words and blocks after the leaf.
  have hfr : ∀ k < 4, fieldOf s1.data.dmem c.mapA k = fieldOf s.data.dmem c.mapA k := fun k hk ↦
    ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
      show s1.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 (8 * k) +
        BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 (8 * k) +
        BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add, ProverAsm.Model.End.Repr.addr_add]
      exact hsame _ (hmap _ (by omega) (by omega))
  have hfresh : ∀ b ∈ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA, ∀ i < b.2,
      c.rc.Fresh (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    (ht.2 b (hG b hb)).2.1 i hi
  have hag : ProverAsm.Model.End.Agree s.data.dmem s1.data.dmem
      (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) := fun b hb i hi ↦
    hsame _ (fresh_not_lim h hrs hA.fixed hlim (hfresh b hb i hi))
  obtain ⟨hHB, hok1⟩ := ProverAsm.Model.End.hints_congr hag (fun _ hx ↦ hx) hfr hok
  have hjt := hintsJt_at h hrs hdirty hA hlim hsame
  have hjf := static_facts h hintsJt_mem
  have hmapF : ∀ i < 32, c.Held (c.mapA + BitVec.ofNat 64 i) := fun i hi ↦ by
    show c.Held (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact held_frame h (by omega)
  have hjtNF : ∀ i < 64, ¬ c.rc.Fresh ((Kraken.label! hintsJtLabel).toBitVec + BitVec.ofNat 64 i) :=
    fun i hi ↦ Shim.Ctx.not_fresh (h.statics.1.2.2.2.1.1 i hi) ((hjf.2.2 i hi).2)
  have hmapIn : ∀ {x : BitVec 64}, InRange c.mapA 32 x → ∃ j < 32, x = c.base + BitVec.ofNat 64 (616 + j) :=
    fun hin ↦ by
      obtain ⟨j, hj, rfl⟩ := inRange_exists (show NoWrap c.mapA 32 by
        show NoWrap (c.base + BitVec.ofNat 64 616) 32
        unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hin
      exact ⟨j, hj, ProverAsm.Model.End.Repr.addr_add _ _ _⟩
  refine ⟨⟨⟨Drop.Hints.hF_ok, by rw [hS]; exact hpre, hdf, ?_, ?_,
      fun b hb ↦ (ht.2 b (hG b hb)).1,
      hndG, ?_⟩, hrdi, hHB.symm, hok1, hjt⟩,
    fun m' ⟨⟨σ', hrp, hlive, hdf'⟩, hH⟩ ↦ ⟨hdf', hH, σ', by rw [hS] at hrp; exact hrp,
      fun b hb ↦ mem_of_mem_eraseAll (by rw [hlive] at hb; exact hb),
      fun b hb hn ↦ by rw [hlive]; exact KeccakGkr.mem_eraseAll hb hn,
      fun b hb ↦ by rw [hlive]; exact not_mem_eraseAll (live_nodup hn.2.1) hb⟩⟩
  · intro q hq
    simp only [Drop.Hints.objs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨fun i hi ↦ hk.getRt (hmapF i hi).2.1 (hmapF i hi).1, ?_, fun i hi ↦ ⟨fun ho ↦ (hmapF i hi).not_fresh
        (hn.2.2.2 _ ho), ?_⟩, ?_⟩
      · show NoWrap (c.base + BitVec.ofNat 64 616) 32
        unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hS]
        show ¬ scratchRet s1.data c.S (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
        rw [ProverAsm.Model.End.Repr.addr_add]
        exact frame_not_scratch h hrsp (by omega) (by omega)
      · exact gotApart_frame h (o := 616) (by simp only; omega) (by simp only; omega)
    · refine ⟨hjt.1, hjt.2.1, fun i hi ↦ ⟨fun ho ↦ hjtNF i hi (hn.2.2.2 _ ho), fun hs ↦ ?_⟩, hjf.2.1⟩
      rw [hS] at hs
      exact (hjf.2.2 i hi).1 (scratchRet_stack h hrsp hs)
  · refine List.pairwise_pair.mpr (Or.symm (Drop.apart_of_off hjt.2.1
      (show NoWrap (c.base + BitVec.ofNat 64 616) 32 by
        unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (by simp only; omega) (by simp only; omega)
      fun i hi hin ↦ ?_))
    obtain ⟨j, hj, he⟩ := hmapIn hin
    exact (hjf.2.2 i hi).1 (he ▸ frame_scratch0 h (by omega))
  · intro b hb i hi
    have hf := hfresh b hb i hi
    refine ⟨fun hs ↦ scratchRet_not_fresh h hrsp (by rwa [hS] at hs) hf, fun q hq hin ↦ ?_⟩
    simp only [Drop.Hints.objs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · obtain ⟨j, hj, he⟩ := hmapIn hin
      exact (held_frame h (show 616 + j < fsz + 8 by omega)).not_fresh (he ▸ hf)
    · obtain ⟨j, hj, he⟩ := inRange_exists hjt.2.1 hin
      exact hjtNF j hj (he ▸ hf)


/-- **`errMap`**: the hint map dropped (`HintsDropSpec`), then `errOps`. -/
theorem errMap_final (h : SHyp c) (hp : Placed code c.k) (hfits : Drop.Hints.hF.P + 8 ≤ c.S)
    (hdrop : Drop.Hints.HintsDropSpec c.rt (hintsDropS c.S)) (hfree : FreeSpec c.rt c.S) :
    Ends c errMap (PErrMap c) := by
  intro g s hA
  obtain ⟨o, sv, hlead, h29, hlt, hb, hok⟩ := hA.p
  have hrs : errMap.rs.take 6 = baseRs := rfl
  refine At2.walk hp hA wErrMap ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : errMap.rs[0]? = some (17, fsz + 8) := rfl
  have hrdi : reg s1.data .rdi = c.mapA := leaf_ptr0 hA0 hA.fixed hm (o := 616) (by decide +kernel)
  have hnd : (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA).Nodup :=
    let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
  refine (give_call h hrs rfl rfl hA hb hm hpc (B := errOps) rfl (lim := [(0, 0, 8)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (G := ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) (todo' := nameOpBlocks g)
    (fun b hb ↦ List.mem_append_right _ hb) (hnd.sublist (List.sublist_append_left _ _))
    (fun b hb ↦ ⟨List.mem_append_left _ hb, fun hb' ↦ List.disjoint_of_nodup_append hnd hb hb'⟩)
    (fun σ ↦ hdrop c.mapA (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) σ) (fun σ hn ht hpre hdf hk hrsp hsame ↦ ?_)
    fun s2 hb2 _ _ ↦ ⟨o, sv, hlead, h29, hlt, hb2⟩).bind fun s2 h2 ↦ errOps_final h hp hfree _ s2 h2
  exact hintsDrop_pc h hfits hrs rfl hA (fun b hb ↦ List.mem_append_right _ hb)
    (hnd.sublist (List.sublist_append_right _ _)) hok (by decide +kernel)
    (fun i h1 h2 ↦ frame_not_ret h hrs hA.fixed (by omega) (Nat.lt_of_lt_of_le h2 (by decide)))
    hrdi σ hn ht hpre hdf hk hrsp hsame

omit [Host] in
/-- The map's four words at `608(%rsp)` in memory that agrees on the frame's bytes `616` to `648`. -/
theorem map_fields {d d' : DataMem}
    (hag : ∀ i, 616 ≤ i → i < 648 → d'.get? (c.base + BitVec.ofNat 64 i) = d.get? (c.base + BitVec.ofNat 64 i))
    (k : Nat) (hk : k < 4) : fieldOf d' c.mapA k = fieldOf d c.mapA k :=
  ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
    show d'.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i) =
      d.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i)
    rw [ProverAsm.Model.End.Repr.addr_add, ProverAsm.Model.End.Repr.addr_add]
    exact hag _ (by omega) (by omega)

/-- After the witness's drop, to `errMap`. -/
theorem afterWit_final (h : SHyp c) (hp : Placed code c.k) (hfits : Drop.Hints.hF.P + 8 ≤ c.S)
    (hdrop : Drop.Hints.HintsDropSpec c.rt (hintsDropS c.S)) (hfree : FreeSpec c.rt c.S) :
    Ends c afterWit (PErrMap c) := by
  intro g s hA
  obtain ⟨o, sv, hlead, h29, hlt, hb, hok⟩ := hA.p
  refine At2.walk hp hA wAfterWit ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine errMap_final h hp hfits hdrop hfree _ s1 (edge_step h rfl hA hb hm hpc (B := errMap) (P' := PErrMap c)
    (σs := []) (p := 6) (lim := []) (by decide +kernel) rfl (by decide +kernel)
    (fresh2_none (by decide +kernel)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
  have hsame' : ∀ a, s1.data.dmem.get? a = s.data.dmem.get? a := fun a ↦ hsame a not_inLim_nil
  have hag : ProverAsm.Model.End.Agree s.data.dmem s1.data.dmem
      (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) := fun _ _ _ _ ↦ hsame' _
  obtain ⟨hHB, hok1⟩ := ProverAsm.Model.End.hints_congr hag (fun _ hx ↦ hx)
    (map_fields (fun _ _ _ ↦ hsame' _)) hok
  exact ⟨o, sv, hlead, h29, hlt, by rw [hHB]; exact hb1, hok1⟩

/-- **The witness's drop's precondition** at a call leaf of a cut `A` past phase A (writing `lim`,
none of the witness's 24 bytes at frame offset `o`), RDI the witness, its blocks `wbl` the last of
`start`'s blocks, the ones its drop frees, covering what it reads: the contract's precondition and
its `Gives`. -/
theorem witDropAt_pc (h : SHyp c) {wa : BitVec 64} {o : Nat} (hwa : wa = c.base + BitVec.ofNat 64 o)
    (ho : 8 ≤ o) (ho' : o + 24 ≤ fsz + 8) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : AtS c A P g s) {todo wbl : List HeapBlock} (hG : ∀ b ∈ wbl, b ∈ todo) (hndG : wbl.Nodup)
    (hwok : WitnessVecOk s.data.dmem wa) (hwfree : wbl.map (·.1) = witnessVecFree s.data.dmem wa)
    (hwreads : ∀ r ∈ witnessVecReads s.data.dmem wa, ∃ b ∈ wbl, Drop.Within r.1 r.2 b.1 b.2)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true)
    (hwit : ∀ i, o ≤ i → i < o + 24 → ¬ InLim (A.envAt c.k g s.data) lim (c.base + BitVec.ofNat 64 i))
    (hrdi : reg s1.data .rdi = wa) (σ : RtState) (hn : RtNow c.rc σ s1.data.dmem)
    (ht : TodoOk c.rc σ todo s1.data.dmem s1.data.dmem)
    (hpre : RtPre c.rt c.S σ s1.data) (hdf : s1.data.df = false) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem)
    (hrsp : rspOf s1.data = c.base)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) :
    (WitnessVecOk s1.data.dmem (reg s1.data .rdi) ∧
      DropGlue.GluePre c.rt c.S σ [(reg s1.data .rdi, 24)] (witnessVecFree s1.data.dmem (reg s1.data .rdi))
        (witnessVecReads s1.data.dmem (reg s1.data .rdi)) wbl s1.data) ∧
    ∀ m', DropGlue.GluePost c.rt c.S σ wbl s1.data m' ∧ HoleKept s1.data m' →
      m'.df = false ∧ HoleKept s1.data m' ∧ ∃ σ', Gives c σ σ' wbl s1.data m' := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  subst hwa
  have hwitIn : ∀ {x : BitVec 64}, InRange (c.base + BitVec.ofNat 64 o) 24 x →
      ∃ j < 24, x = c.base + BitVec.ofNat 64 (o + j) :=
    fun hin ↦ by
      obtain ⟨j, hj, rfl⟩ := inRange_exists (show NoWrap (c.base + BitVec.ofNat 64 o) 24 by
        unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hin
      exact ⟨j, hj, ProverAsm.Model.End.Repr.addr_add _ _ _⟩
  have hfresh : ∀ b ∈ wbl, ∀ i < b.2, c.rc.Fresh (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    (ht.2 b (hG b hb)).2.1 i hi
  have hag24 : AgreeAt s.data.dmem s1.data.dmem (c.base + BitVec.ofNat 64 o) 24 := fun i hi ↦ by
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hsame _ (hwit (o + i) (by omega) (by omega))
  have hagR : ∀ r ∈ witnessVecReads s.data.dmem (c.base + BitVec.ofNat 64 o), AgreeAt s.data.dmem s1.data.dmem r.1 r.2 := by
    intro r hr i hi
    obtain ⟨b, hb, hw⟩ := hwreads r hr
    have hlb := (ht.2 b (hG b hb)).1
    have hnwb := (hn.2.1.2.2 b hlb).2.1
    have hin : InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i) := by
      unfold Drop.Within at hw
      unfold NoWrap at hnwb
      rw [inRange_iff hnwb, toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨j, hj, he⟩ := inRange_exists hnwb hin
    rw [he]
    exact hsame _ (fresh_not_lim h hrs hA.fixed hlim (hfresh b hb j hj))
  obtain ⟨hF, hR, hOk⟩ := witness_congr hag24 hagR hwok
  rw [hrdi]
  refine ⟨⟨hOk, hpre, hdf, ?_, ?_, by rw [hF]; exact hwfree, hndG,
    fun b hb ↦ ⟨(ht.2 b (hG b hb)).1, (ht.2 b (hG b hb)).2.2.2⟩,
    ?_, by rw [hR]; exact hwreads⟩, fun m' ⟨⟨σ', hrp, hlive, hdf'⟩, hH⟩ ↦ ⟨hdf', hH, σ', hrp,
    fun b hb ↦ mem_of_mem_eraseAll (by rw [hlive] at hb; exact hb),
    fun b hb hn ↦ by rw [hlive]; exact KeccakGkr.mem_eraseAll hb hn,
    fun b hb ↦ by rw [hlive]; exact not_mem_eraseAll (live_nodup hn.2.1) hb⟩⟩
  · exact callerObjs_frame h hn hk hrsp fun q hq ↦ ⟨o, 24, by
      simp only [List.mem_singleton] at hq; rw [hq], by omega, by omega, by omega⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact gotApart_frame h (o := o) (by omega) (by omega)
  · intro b hb i hi
    have hf := hfresh b hb i hi
    refine ⟨fun q hq hin ↦ ?_, fun hs ↦ scratchRet_not_fresh h hrsp hs hf⟩
    simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨j, hj, he⟩ := hwitIn hin
    exact (held_frame h (show o + j < fsz + 8 by omega)).not_fresh (he ▸ hf)

/-- `witDropAt_pc` for the witness at `240(%rsp)` (`SC.witA`). -/
theorem witDrop_pc (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : AtS c A P g s) {todo wbl : List HeapBlock} (hG : ∀ b ∈ wbl, b ∈ todo) (hndG : wbl.Nodup)
    (hwok : WitnessVecOk s.data.dmem c.witA) (hwfree : wbl.map (·.1) = witnessVecFree s.data.dmem c.witA)
    (hwreads : ∀ r ∈ witnessVecReads s.data.dmem c.witA, ∃ b ∈ wbl, Drop.Within r.1 r.2 b.1 b.2)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true)
    (hwit : ∀ i, 248 ≤ i → i < 272 → ¬ InLim (A.envAt c.k g s.data) lim (c.base + BitVec.ofNat 64 i))
    (hrdi : reg s1.data .rdi = c.witA) (σ : RtState) (hn : RtNow c.rc σ s1.data.dmem)
    (ht : TodoOk c.rc σ todo s1.data.dmem s1.data.dmem)
    (hpre : RtPre c.rt c.S σ s1.data) (hdf : s1.data.df = false) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem)
    (hrsp : rspOf s1.data = c.base)
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) :
    (WitnessVecOk s1.data.dmem (reg s1.data .rdi) ∧
      DropGlue.GluePre c.rt c.S σ [(reg s1.data .rdi, 24)] (witnessVecFree s1.data.dmem (reg s1.data .rdi))
        (witnessVecReads s1.data.dmem (reg s1.data .rdi)) wbl s1.data) ∧
    ∀ m', DropGlue.GluePost c.rt c.S σ wbl s1.data m' ∧ HoleKept s1.data m' →
      m'.df = false ∧ HoleKept s1.data m' ∧ ∃ σ', Gives c σ σ' wbl s1.data m' :=
  witDropAt_pc h (o := 248) rfl (by decide) (by decide) hrs hA hG hndG hwok hwfree hwreads hlim hwit
    hrdi σ hn ht hpre hdf hk hrsp hsame

/-- **`errWit`**: the witness dropped (`WitnessVecDropSpec`), then `errMap`. -/
theorem errWit_final (h : SHyp c) (hp : Placed code c.k) (hfits : Drop.Hints.hF.P + 8 ≤ c.S)
    (hdrop : Drop.Hints.HintsDropSpec c.rt (hintsDropS c.S)) (hfree : FreeSpec c.rt c.S)
    (hwit : WitnessVecDropSpecH c.rt c.S) :
    Ends c errWit (PErrWit c) := by
  intro g s hA
  obtain ⟨o, sv, wbl, hlead, h29, hlt, hb, hok, hwok, hwfree, hwreads⟩ := hA.p
  have hrs : errWit.rs.take 6 = baseRs := rfl
  refine At2.walk hp hA wErrWit ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : errWit.rs[0]? = some (17, fsz + 8) := rfl
  have hrdi : reg s1.data .rdi = c.witA := leaf_ptr0 hA0 hA.fixed hm (o := 248) (by decide +kernel)
  have hnd : (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++ wbl).Nodup :=
    let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
  refine (give_call h hrs rfl rfl hA hb hm hpc (B := afterWit) rfl (lim := [(0, 0, 8)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (sg := []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := wbl)
    (todo' := nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA)
    (fun b hb ↦ List.mem_append_right _ hb) (hnd.sublist (List.sublist_append_left _ _))
    (fun b hb ↦ ⟨List.mem_append_left _ hb, fun hb' ↦ List.disjoint_of_nodup_append hnd hb hb'⟩)
    (fun σ ↦ hwit σ wbl) (fun σ hn ht hpre hdf hk hrsp hsame ↦ ?_)
    fun s2 hb2 hkeep hheld ↦ ?_).bind fun s2 h2 ↦ afterWit_final h hp hfits hdrop hfree _ s2 h2
  · exact witDrop_pc h hrs hA (fun b hb ↦ List.mem_append_right _ hb)
      (hnd.sublist (List.sublist_append_right _ _)) hwok hwfree hwreads (by decide +kernel)
      (fun i h1 h2 ↦ frame_not_ret h hrs hA.fixed (by omega) (Nat.lt_of_lt_of_le h2 (by decide)))
      hrdi σ hn ht hpre hdf hk hrsp hsame
  · -- `errMap`'s facts after the drop.
    have hagF : ∀ i, 8 ≤ i → i < fsz + 8 →
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
      fun i h8 hi ↦ hheld _ (held_frame h hi) (frame_not_ret h hrs hA.fixed h8 hi)
    have hag : ProverAsm.Model.End.Agree s.data.dmem s2.data.dmem
        (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) := fun b hb i hi ↦
      hkeep b (List.mem_append_left _ (List.mem_append_right _ hb))
        (fun hw ↦ List.disjoint_of_nodup_append hnd (List.mem_append_right _ hb) hw) i hi
    obtain ⟨hHB, hok1⟩ := ProverAsm.Model.End.hints_congr hag (fun _ hx ↦ hx)
      (map_fields fun i h1 h2 ↦ hagF i (by omega) (Nat.lt_of_lt_of_le h2 (by decide))) hok
    exact ⟨o, sv, hlead, h29, hlt, by rw [hHB]; exact hb2, hok1⟩

/-- **The failures**: each failure cut's end. -/
theorem errWalk (h : SHyp c) (hp : Placed code c.k) (hfits : Drop.Hints.hF.P + 8 ≤ c.S)
    (hdrop : Drop.Hints.HintsDropSpec c.rt (hintsDropS c.S)) (hfree : FreeSpec c.rt c.S)
    (hwit : WitnessVecDropSpecH c.rt c.S) : ErrWalk c :=
  ⟨errNames_final h hp hfree, errOps_final h hp hfree, errMap_final h hp hfits hdrop hfree, errWit_final h hp hfits hdrop hfree hwit⟩

end

end

#guard_axioms errWalk

end ProverX64V3Clmul.Shim.StartK
