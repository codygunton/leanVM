module

public import ProverAsm.Contract.Prove.BuildEntry
public import ProverAsm.Witness.LayoutBuild
public import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# One state at the build's start with one thread (x86-64)

- **`build_entry_placed`**: at one state at directive 118 of `prove_execution`, `BuildPreHeld`, the pool's placement and `TausFit` hold together, on each host with the facts of `HostFacts` and a stack of at most `0x40000` bytes. The
  memory is the one of `FillPool.lean`, with the frame and the arguments between the GOT slots and the image.
- **`build_together`**: **all premises of the clause of P.05 on the build hold together**, on the host of `FixedTogether.lean`.
- **`build_runs`**: so the clause says something there: from this state the build reaches 2656 with the pool placed and `IN_TASK` clear, or it is at a stop.

**What it does not show.** That a run of the prover reaches this state: the arguments are those of `LayoutBuild.lean`, with an empty trace, a layout that no program has, and no bytecode count. A pool of two threads or more: with one thread the
prover sets no pool up.
-/

namespace ProverAsm.Witness.ColdFill

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp ex pg ins bk pl fr1Ws layWs plWs pgWs bkWs argsB sB layout0 length_ws usz_ws wordOf_ws vecEmpty rowsEmpty holds_z wordAt_z layoutAt_of rowsBlocks_nil toNat_off inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open XmssAsm.Witness (HoldsAt)

@[expose] public section

/-! ## The state -/

/-- The execution's words: those of `LayoutBuild.lean`, with no bytecode count. -/
def execK : List Nat := [0, 8, 0, 1, 0, 4, 0] ++ (List.replicate 6 [0, 8, 0, 0]).flatten ++ [0, 8, 0, 1, 0, 0]

/-- The frame and the arguments. -/
def entsK : List Ent := [(rsp, 2432, fr1Ws.flatMap w), (rsp + 2432#64, 208, layWs.flatMap w), (rsp + 2640#64, 248, z 248),
  (pg, 24, pgWs.flatMap w), (ins, 48, z 48), (ex, 296, execK.flatMap w), (bk, 24, bkWs.flatMap w), (pl, 5040, plWs.flatMap w)]

/-- The regions that the arguments are read from. -/
def inRegsK : List (BitVec 64 × Nat) := [(pg, 24), (ins, 48), (ex, 296), (bk, 24), (rsp + 2432#64, 208), (pl, 5040)]

/-- The arguments. -/
def argsK : BuildArgs := { argsB with bytecodeCount := #[], inputs := fun p ↦ InRegions inRegsK p }

section
variable [Host] (G C : Label → Nat)

/-- The memory. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] def dK : DataMem := storeAll (dO G C) entsK

/-- The state at 118. -/
def mK : MachineData := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := sB.regs, dmem := dK G C }

/-- A state at the entry of the function whose frame this is. -/
def mE : MachineData := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := { rsp := 0x100B48, rsi := 0x300000 }, dmem := dK G C }

/-- The scratch of the one worker. -/
abbrev scK : Scratches := ⟨fun _ ↦ tbP, C scratchDtpoffLabel, fun _ ↦ scratchEmpty⟩

end

end

public section

theorem entsK_len : ∀ e ∈ entsK, e.2.2.length = e.2.1 := by decide +kernel

theorem layOkK : LayOk (entsK.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

section
variable [Host] {G C : Label → Nat} {B S : Nat} {q : BitVec 64}

theorem holdK {e : Ent} (he : e ∈ entsK) : HoldsAt (dK G C) e.1 e.2.2 := by
  unfold dK
  exact holdsAt_storeAll entsK _ entsK_len layOkK e he

theorem k_fr1 : HoldsAt (dK G C) rsp (fr1Ws.flatMap w) := holdK (e := (rsp, 2432, fr1Ws.flatMap w)) (List.mem_of_getElem? (i := 0) rfl)
theorem k_lay : HoldsAt (dK G C) (rsp + 2432#64) (layWs.flatMap w) := holdK (e := ((rsp + 2432#64), 208, layWs.flatMap w)) (List.mem_of_getElem? (i := 1) rfl)
theorem k_pg : HoldsAt (dK G C) pg (pgWs.flatMap w) := holdK (e := (pg, 24, pgWs.flatMap w)) (List.mem_of_getElem? (i := 3) rfl)
theorem k_ins : HoldsAt (dK G C) ins (z 48) := holdK (e := (ins, 48, z 48)) (List.mem_of_getElem? (i := 4) rfl)
theorem k_ex : HoldsAt (dK G C) ex (execK.flatMap w) := holdK (e := (ex, 296, execK.flatMap w)) (List.mem_of_getElem? (i := 5) rfl)
theorem k_bk : HoldsAt (dK G C) bk (bkWs.flatMap w) := holdK (e := (bk, 24, bkWs.flatMap w)) (List.mem_of_getElem? (i := 6) rfl)
theorem k_pl : HoldsAt (dK G C) pl (plWs.flatMap w) := holdK (e := (pl, 5040, plWs.flatMap w)) (List.mem_of_getElem? (i := 7) rfl)

omit [Host] in
theorem entsK_at : ∀ e ∈ entsK, 0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x220018 := by decide +kernel

/-- Off the arguments the memory is the one of the fill. -/
theorem sameK (h : q.toNat < 0x100000 ∨ 0x220018 ≤ q.toNat) : (dK G C).get? q = (dO G C).get? q := by
  unfold dK
  refine get?_storeAll_out q entsK _ fun e he i hi e' ↦ ?_
  rw [entsK_len e he] at hi
  have h1 := entsK_at e he
  have h2 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := toNat_off rfl i (by omega)
  rw [e'] at h2
  omega

theorem someK (h : q.toNat < 0x40001000) : ((dK G C).get? q).isSome := by
  by_cases h1 : ∃ e ∈ entsK, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdK he i (by rw [entsK_len e he]; exact hi)]
    rfl
  · unfold dK
    rw [get?_storeAll_out q entsK _ fun e he i hi e' ↦ h1 ⟨e, he, e' ▸ ProverAsm.Runtime.inRange_add (by rwa [entsK_len e he] at hi)⟩]
    exact keptO (dX_some h)

theorem keptK : Kept (dO G C) (dK G C) := fun q hq ↦ by
  by_cases h : q.toNat < 0x40001000
  · exact someK h
  · rwa [sameK (.inr (by omega))]

/-! ## Where the bytes are -/

/-- A region of the image is among the GOT slots or in the windows, by address. -/
theorem image_where (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed ++ proveImageAll.writable) (hq : InRange r.1 r.2 q) :
    q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) := by
  obtain ⟨A, e, h⟩ := region_at hF hr
  have key : ∀ l, ImageWindows.Inside (ImageWindows.idxAddr proveLabels) (fun _ ↦ 0x4000) l r → 0x1000000 ≤ q.toNat := fun l ⟨D, e', h1, h2⟩ ↦ by
    have hD : D % 2 ^ 64 = A % 2 ^ 64 := by
      have := congrArg BitVec.toNat (e'.symm.trans e)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have h1 : 0x1000000 + 0x4000 * proveLabels.idxOf l ≤ D := h1
    have h2 : D + r.2 ≤ 0x1000000 + 0x4000 * proveLabels.idxOf l + 0x4000 := h2
    have hn := hF.few
    have hx : proveLabels.idxOf l ≤ proveLabels.length := List.idxOf_le_length
    rw [e'] at hq
    have := rgN hq (by omega)
    omega
  have hq' := hq
  rw [e] at hq'
  have := rgN hq' (by omega)
  rcases List.mem_append.mp hr with hr | hr
  · rcases ImageWindows.fixed_inside (windows hF) prove_fits hr with ⟨l, -, h'⟩ | ⟨l, hl, rfl⟩
    · exact .inr ⟨key l h', this.2.trans_le h⟩
    · obtain ⟨e2, h1, h2⟩ := hF.slot l (List.mem_append_left _ hl)
      rw [show ((gotAddr l, 8) : BitVec 64 × Nat).1 = _ from e2] at hq
      have := rgN hq (by dsimp only; omega)
      dsimp only at this
      exact .inl (by omega)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact .inr ⟨key s.1 (ImageWindows.static_inside (windows hF) prove_fits hs), this.2.trans_le h⟩

theorem same_image (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : (dK G C).get? q = (dO G C).get? q :=
  sameK (by have := image_where hF (List.mem_append_left _ hr) hq; omega)

theorem rspK : rspOf (mK G C) = 0x100000#64 := rfl

theorem rspE : rspOf (mE G C) = 0x100B48#64 := rfl

omit [Host] in
theorem low_of {a : Nat} (h : S ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a - BitVec.ofNat 64 S = BitVec.ofNat 64 (a - S) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem lowK (hS : S ≤ 0x40000) : rspOf (mK G C) - BitVec.ofNat 64 S = BitVec.ofNat 64 (0x100000 - S) := low_of (a := 0x100000) (by omega) (by decide)

theorem lowE (hS : S ≤ 0x40000) : rspOf (mE G C) - BitVec.ofNat 64 (S + 2888) = BitVec.ofNat 64 (0x100000 - S) :=
  (low_of (a := 0x100B48) (S := S + 2888) (by omega) (by decide)).trans (congrArg _ (by omega))

theorem scrE (hS : S ≤ 0x40000) (h : scratchRet (mE G C) (S + 2888) q) : 0xC0000 ≤ q.toNat ∧ q.toNat < 0x100B50 := by
  unfold scratchRet at h
  rw [lowE hS] at h
  have := rgN h (by omega)
  omega

theorem fragK (h : Fragment.InFrag (mK G C) 2888 q) : 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := by
  have e : Fragment.fragBase (mK G C) = BitVec.ofNat 64 0xFFFF8 := BitVec.eq_of_toNat_eq ((Fragment.fragBase_toNat (by rw [rspK]; decide)).trans (by rw [rspK]; decide))
  unfold Fragment.InFrag at h
  rw [e] at h
  have := rgN h (by decide)
  omega

theorem stackK (h8 : 8 ≤ S) (hS : S ≤ 0x40000) (h : scratch (mK G C) S q ∨ Fragment.InFrag (mK G C) 2888 q) : scratchRet (mE G C) (S + 2888) q := by
  have hb : 0x100000 - S ≤ q.toNat ∧ q.toNat < 0x100B48 := by
    rcases h with h | h
    · have h : InRange (rspOf (mK G C) - BitVec.ofNat 64 S) S q := h
      rw [lowK hS] at h
      have := rgN h (by omega)
      omega
    · have := fragK h
      omega
  unfold scratchRet
  rw [lowE hS]
  exact rgN' (A := 0x100000 - S) (n := S + 2888 + 8) ⟨by omega, by omega⟩ (by omega)

/-! ## The runtime, the pool and the image -/

omit [Host] in
theorem ownK (h : σC.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  have := own_iff.1 h
  omega

theorem rtK (hF : HostFacts G C) : RtAt (wrt B) σC (dK G C) := by
  obtain ⟨-, h1, h2, -, h3, -⟩ := rtPreO (B := B) (S := 0) hF (by decide)
  refine RtAt.of_keep ⟨h1, h2, h3⟩ keptK (fun p hp ↦ sameK (.inr (by have := ownK hp; omega))) fun l hl i hi ↦ sameK (.inl ?_)
  obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

theorem rtPreK (hF : HostFacts G C) (hS : S ≤ 0x40000) : RtPre (wrt B) S σC (mK G C) := by
  obtain ⟨h1, h2, h3⟩ := rtK (B := B) hF
  have key : ∀ {q}, scratchRet (mK G C) S q → 0xC0000 ≤ q.toNat ∧ q.toNat < 0x100008 := fun h ↦ by
    unfold scratchRet at h
    rw [lowK hS] at h
    have := rgN h (by omega)
    omega
  refine ⟨⟨show S ≤ 0x100000 by omega, show 0x100000 + 8 ≤ 2 ^ 64 by decide, fun i hi ↦ ?_⟩, h1, h2, fun q hq ho ↦ ?_, h3, fun l hl i hi hs ↦ ?_⟩
  · have := key (ProverAsm.Runtime.inRange_add hi)
    exact someK (by omega)
  · have := key hq
    have := ownK ho
    omega
  · have := key hs
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

theorem static_same (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (hq : InRange (addrOf s.1) s.2 q) : (dK G C).get? q = (dO G C).get? q :=
  sameK (.inr (by have := static_low hF hs hq; omega))

theorem readyK (hF : HostFacts G C) : PoolReady σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (scK C) (dK G C) := by
  have h1 : ¬ 2 ≤ 1 := by decide
  obtain ⟨⟨a0, -, a1, a2, a3, a4, -, a5, a6⟩, a7, -, -⟩ := readyO (B := 0) (S := 0) hF
  refine ⟨⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree a0 fun i hi ↦ static_same hF two_statics.1 (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide))), fun h ↦ absurd h h1,
    a1.of_agree fun i hi ↦ sameK (.inr (by have := workerO hF (ProverAsm.Runtime.inRange_add hi); omega)), tlsScratch_congr a2 keptK fun _ _ q hq ↦ sameK (.inr ?_), a3, a4, fun h ↦ absurd h h1,
    fun i hi ↦ keptK _ (a5 i hi), ProverX64V3Clmul.Runtime.NoPanic.of_agree a6 fun i hi ↦ static_same hF dispatch_statics.2 (ProverAsm.Runtime.inRange_add hi)⟩, a7, fun h ↦ absurd h h1, fun h ↦ absurd h h1,
    fun _ h0 hi _ ↦ absurd hi (by omega)⟩
  have := scratchC hF (.inl hq)
  omega

theorem gptK (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dK G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dO G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
  static_same hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)

theorem blocksK (hF : HostFacts G C) : gPowBlocks (dK G C) = gPowBlocks (dC G C) := (gPowBlocks_same fun _ hi ↦ gptK hF hi).trans (blocksO hF)

theorem tablesK (hF : HostFacts G C) : GPowTablesAt σC (dK G C) ∧ TablesBuilt (dK G C) := by
  have E := entryO (B := 0) (S := 0) hF (by decide)
  refine ⟨gPowTables_same E.gTables (fun _ hi ↦ gptK hF hi) fun q hq ↦ sameK (.inr (by have := block_at hF (blocksO hF ▸ hq); omega)), (wordOf_congr fun i hi ↦ ?_).trans E.built⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact gptK hF (by omega)

theorem holeK (hF : HostFacts G C) : HoleUnmapped (dK G C) := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  rw [sameK (.inr (by omega)), sameO_far hF (by omega), dC, dX_get, ite_eq_right (by omega)]
  rfl

theorem placementK (hF : HostFacts G C) : Wave0.Runtime.PoolPlacement σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (scK C) (dK G C) := by
  have h := placementO (B := 0) (S := 0) hF (by decide)
  refine ⟨fun q hq ↦ h.scratch q (disp_one rfl hq), h.starts, h.tables, fun q hq ↦ ?_⟩
  have := h.buffers q ((blocksO hF).symm ▸ blocksK hF ▸ hq)
  exact ⟨fun hx ↦ this.1 (disp_one rfl hx), this.2⟩

theorem inTaskK (hF : HostFacts G C) : WordAt (dK G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 :=
  (entryO (B := 0) (S := 0) hF (by decide)).inTask.of_agree fun i hi ↦ sameK (.inr (show 0x220018 ≤ (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i).toNat by
    have h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 (tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have := localC hF proveImageAll_statics.inTask h
    omega))

/-- A byte below the heap or of the thread's block is none of the runtime's, in no block and in no object of the call. -/
theorem off_runK (hS : S ≤ 0x40000) (h : q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ 0x30000000 ≤ q.toNat) :
    OffRun σC (S + 2888) 0 (fun _ ↦ False) 0 0 (mE G C) q := by
  refine ⟨fun ho ↦ by have := ownK ho; omega, fun b hb hx ↦ by have := live_at hb hx; omega, ?_⟩
  rintro (hx | hx | hx | hx)
  · exact hx
  · have hx : InRange (BitVec.ofNat 64 0x300000) 32 q := hx
    have := rgN hx (by decide)
    omega
  · exact absurd hx (Nat.not_lt_zero _)
  · have := scrE hS hx
    omega

theorem callK (hF : HostFacts G C) (hS : S ≤ 0x40000) : CallImage proveImageAll σC tbP (C scratchDtpoffLabel) (S + 2888) 0 (fun _ ↦ False) 0 0 (mE G C) where
  link := link_ok hF
  file := (fileO hF).of_same fun _ hr _ hq ↦ same_image hF hr hq
  loader := (loader_at hF).of_same fun _ hr _ hq ↦ (same_image hF hr hq).trans ((sameO (ne_of_fixed hF hr hq)).trans (dC_fixed hF hr hq))
  held := {
    held := fun r hr ↦ ⟨fun i hi ↦ someK (by have := image_where hF hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ off_runK hS (by have := image_where hF hr hq; omega)⟩
    cells := fun r hr ↦ by
      obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
      have key : ∀ q, InRange r.1 r.2 q → 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := fun q hq ↦ by
        rw [e] at hq
        have := rgN hq (by omega)
        omega
      exact ⟨fun i hi ↦ someK (by have := key _ (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ off_runK hS (.inr (.inr (key q hq).1))⟩
    cellsNoWrap := (EntryProve.held_apart hF).cellsNoWrap
    cellsGot := (EntryProve.held_apart hF).cellsGot
    cellsOff := (EntryProve.held_apart hF).cellsOff
    cellsApart := (EntryProve.held_apart hF).cellsApart }

/-! ## What the call holds -/

/-- The bytes that the call holds. -/
noncomputable abbrev holdOfK (G C : Label → Nat) : HoldSet := warmHold σC tbP 1 0 0 (scK C) (mE G C).dmem

theorem fixed_where (hF : HostFacts G C) (h : InRegions proveImageAll.fixed q) : (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ GotApart q 1 := by
  obtain ⟨r, hr, hq⟩ := h
  exact ⟨image_where hF (List.mem_append_left _ hr) hq, got_one ((link_ok hF).got r (List.mem_append_left _ hr)) hq⟩

theorem tls_where (hF : HostFacts G C) {i : Nat} (h : TlsByte (scK C) i q) (hi : i < 1) : 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := by
  rcases h with h | h | ⟨h0, -⟩
  · have := scratchC hF (.inl h)
    have := (scratch_addr hF).2
    omega
  · exact workerO hF h
  · omega

/-- **A held byte** is a GOT slot's or from the image on, and none of the runtime's slots. -/
theorem held_where (hF : HostFacts G C) (h : (holdOfK G C).F q) : (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat) ∧ GotApart q 1 := by
  have hi : 0x1000000 ≤ q.toNat → (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat) ∧ GotApart q 1 := fun h ↦ ⟨.inr h, WarmProve.got_byte hF (by omega)⟩
  rcases h with h | (h | ⟨r, hr, h⟩ | h | ⟨i, hi', h⟩) | ⟨b, hb, -, h⟩
  · have h : 2 ^ 62 ≤ q.toNat := h.1
    exact hi (by omega)
  · have := fixed_where hF h
    exact ⟨this.1.imp_right (·.1), this.2⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact hi (static_low hF (warmStatics_prove l hl) h).1
  · have := localC hF proveImageAll_statics.inTask h
    exact hi (by omega)
  · exact hi (by have := tls_where hF h hi'; omega)
  · exact hi (by have := live_at hb h; omega)

theorem heldK (hF : HostFacts G C) (hS : S ≤ 0x40000) : HeldAt (holdOfK G C) (S + 2888) σC (mE G C) where
  toHeld := warmHold_held (cold := none) (cell := tbP + addrOf workerIdDtpoffLabel) (callK hF hS) (rtK (B := 0) hF).2.1 (readyK hF) (holeK hF)
  stack q hq hx := by
    have := (held_where hF hq).1
    have := scrE hS hx
    omega
  got l hl i hi hx := (held_where hF hx).2 l hl i hi (ProverAsm.Runtime.inRange_self (by decide))

theorem baseK (hF : HostFacts G C) (hS : S ≤ 0x40000) :
    WarmBaseAt none σC (mE G C) tbP (C scratchDtpoffLabel) (S + 2888) 0 (fun _ ↦ False) 0 0 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (scK C) where
  image := callK hF hS
  poolReady := readyK hF
  tbs := rfl
  offEq := rfl
  inTask := inTaskK hF
  hole := holeK hF
  cells i hi q hq hx := by
    have := tls_where hF hq hi
    have := (fixed_where hF hx).1
    omega
  threads i h0 hi := by omega

theorem startK (hF : HostFacts G C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : WarmAtStart none (mE G C) S σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) tbP (scK C) (mK G C) where
  ready := readyK hF
  tables := (tablesK hF).1
  inTask := inTaskK hF
  hole := holeK hF
  image := HeldTo.of_at (heldK hF hS) (heldK hF hS).toHeld rfl (fun q hq ↦ ⟨.inr (.inl (.inl hq)), fun hx ↦ by
      have hx : 2 ^ 62 ≤ q.toNat := hx.1
      have := (fixed_where hF hq).1
      omega⟩) (fun b hb q hq hx ↦ by
      have := live_at (mem_warm.1 hb).1 hx
      have := (fixed_where hF hq).1
      omega) (fun _ ↦ stackK h8 hS) (baseK hF hS).cells
  cellOff := by
    have h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 (tbP + addrOf inTaskDtpoffLabel) := ProverAsm.Runtime.inRange_self (by decide)
    have := localC hF proveImageAll_statics.inTask h
    dsimp only at this
    refine ⟨⟨fun ho ↦ ?_, fun b hb hx ↦ ?_⟩, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have := ownK ho
      omega
    · have := live_at hb hx
      omega
    · have := scrE hS (stackK h8 hS (.inl hx))
      omega
    · have := fragK hx
      omega
  cellScr i _ hx := by
    have h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 (tbP + addrOf inTaskDtpoffLabel) := ProverAsm.Runtime.inRange_self (by decide)
    have := localC hF proveImageAll_statics.inTask h
    have := scratchC hF (.inl hx)
    have := (locals_apart hF).2.1
    dsimp only at *
    omega

/-! ## The arguments -/

theorem exec_mK : proveBuildLoc.exec (mK G C) = ex := by
  show BitVec.ofNat 64 (wordOf (dK G C) (off rsp 192) 8) = ex
  rw [wordOf_ws (b := off rsp 192) k_fr1 24 ex.toNat (by decide +kernel) (by decide) (by decide +kernel) (by decide)]
  decide

/-- The arguments hold in a memory that holds their bytes. -/
theorem at_ofK (d : DataMem) (hpg : HoldsAt d pg (pgWs.flatMap w)) (hins : HoldsAt d ins (z 48)) (hex : HoldsAt d ex (execK.flatMap w)) (hbk : HoldsAt d bk (bkWs.flatMap w))
    (hly : HoldsAt d (rsp + 2432#64) (layWs.flatMap w)) (hpl : HoldsAt d pl (plWs.flatMap w)) : argsK.At proveBuildLoc (mK G C) d := by
  rw [BuildArgs.At, exec_mK, show proveBuildLoc.blocks (mK G C) = bk from rfl, show proveBuildLoc.program (mK G C) = pg from rfl, show proveBuildLoc.layout (mK G C) = rsp + 2432#64 from rfl]
  refine ⟨⟨⟨by unfold NoWrap; decide, usz_ws hex 3 _ (by decide) (by decide) (by decide) (by decide),
      vecEmpty hex 0 (by decide) (by decide) (by decide) (by decide) (by decide), by unfold NoWrap; decide,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    usz_ws hex 0 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 5 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 6 _ (by decide) (by decide) (by decide) (by decide),
    ⟨rowsEmpty _ _ hex 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold NoWrap; decide),
      ⟨8, ⟨0, usz_ws hex 31 _ (by decide) (by decide) (by decide) (by decide), usz_ws hex 32 _ (by decide) (by decide) (by decide) (by decide),
        usz_ws hex 33 _ (by decide) (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      usz_ws hex 34 _ (by decide) (by decide) (by decide) (by decide)⟩,
    usz_ws hex 35 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 36 _ (by decide) (by decide) (by decide) (by decide)⟩, ?_, ?_,
    usz_ws hbk 0 _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  · refine ⟨ins, ⟨1, usz_ws hpg 0 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 1 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 2 _ (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by simpa [argsK, argsB] using hi
    exact ⟨mapped_of hins 48 (by decide), by unfold NoWrap; decide, holds_z hins 0 1 (by decide) (by decide),
      wordAt_z hins 4 4 (by decide) (by decide), wordAt_z hins 8 4 (by decide) (by decide), wordAt_z hins 12 4 (by decide) (by decide)⟩
  · exact ⟨vecEmpty hbk 0 (by decide) (by decide) (by decide) (by decide) (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact layoutAt_of hly hpl

theorem atK : argsK.At proveBuildLoc (mK G C) (dK G C) := at_ofK _ k_pg k_ins k_ex k_bk k_lay k_pl

/-- A region of the arguments holds in each memory that agrees with this one on them. -/
theorem agreeK {d : DataMem} (hd : ∀ p, argsK.inputs p → d.get? p = (dK G C).get? p) {a : BitVec 64} {bs : List UInt8} (h : HoldsAt (dK G C) a bs) (n : Nat) (hl : bs.length = n)
    (hr : (a, n) ∈ inRegsK) : HoldsAt d a bs := fun i hi ↦ (hd _ ⟨_, hr, ProverAsm.Runtime.inRange_add (hl ▸ hi)⟩).trans (h i hi)

/-- A byte of the arguments is the caller's. -/
theorem callerK (hF : HostFacts G C) (hS : S ≤ 0x40000) (h : 0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) : CallerByte (holdOfK G C) (S + 2888) (mE G C) σC (mK G C) q where
  some := someK (by omega)
  own ho := by
    have := ownK ho
    omega
  got := WarmProve.got_byte hF (by omega)
  stack hx := by
    have := scrE hS hx
    omega
  held hx := by
    have := (held_where hF hx).1
    omega

theorem readsK : buildReads proveBuildLoc (mK G C) = [(ex, 296), (bk, 24), (pg, 24), (ins, 48)] := by
  have h8 : wordOf (mK G C).dmem (off pg 8) 8 = ins.toNat := wordOf_ws (b := off pg 8) k_pg 1 _ (by decide) (by decide) (by decide) (by decide)
  have h16 : wordOf (mK G C).dmem (off pg 16) 8 = 1 := wordOf_ws (b := off pg 16) k_pg 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [buildReads, exec_mK, show proveBuildLoc.blocks (mK G C) = bk from rfl, show proveBuildLoc.program (mK G C) = pg from rfl, h8, h16]
  rfl

theorem traceK : traceBlocks (mK G C).dmem (off (proveBuildLoc.exec (mK G C)) 56) = [] := by
  rw [exec_mK]
  show traceBlocks (dK G C) (off ex 56) = []
  have e := fun k (hk : k < execK.length) (b : BitVec 64) (hb : b = ex + BitVec.ofNat 64 (8 * k)) ↦
    wordOf_ws (n := execK[k]) (k_ex (G := G) (C := C)) k hk hb rfl ((by decide : ∀ x ∈ execK, x < 2 ^ 64) _ (List.getElem_mem hk))
  rw [traceBlocks,
    rowsBlocks_nil ((e 7 (by decide) (off ex 56) (by decide)).trans rfl) ((e 9 (by decide) (off (off ex 56) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 11 (by decide) (off (off ex 56) 32) (by decide)).trans rfl) ((e 13 (by decide) (off (off (off ex 56) 32) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 15 (by decide) (off (off ex 56) 64) (by decide)).trans rfl) ((e 17 (by decide) (off (off (off ex 56) 64) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 19 (by decide) (off (off ex 56) 96) (by decide)).trans rfl) ((e 21 (by decide) (off (off (off ex 56) 96) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 23 (by decide) (off (off ex 56) 128) (by decide)).trans rfl) ((e 25 (by decide) (off (off (off ex 56) 128) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 27 (by decide) (off (off ex 56) 160) (by decide)).trans rfl) ((e 29 (by decide) (off (off (off ex 56) 160) 16) (by decide)).trans rfl),
    ownedBlock, e 31 (by decide) (off (off ex 56) 192) (by decide)]
  simp only [List.append_nil, List.nil_append]
  exact ite_eq_left (by decide)

omit [Host] in
theorem takenK : argsK.taken = [] := by simp [BuildArgs.taken, argsK, argsB]

theorem regionsK : argRegions argsK (mK G C) = [(ex, 296), (bk, 24), (pg, 24), (ins, 48)] := by
  rw [argRegions, readsK, takenK, traceK]
  rfl

theorem placeK : vecBlock (mK G C).dmem (off (proveBuildLoc.layout (mK G C)) 72) 24 = (pl, 5040) := by
  have hL : proveBuildLoc.layout (mK G C) = rsp + 2432#64 := rfl
  have e1 : wordOf (dK G C) (off (off (rsp + 2432#64) 72) 8) 8 = pl.toNat := wordOf_ws k_lay 10 pl.toNat (by decide) (by decide) (by decide) (by decide)
  have e2 : wordOf (dK G C) (off (rsp + 2432#64) 72) 8 = 210 := wordOf_ws k_lay 9 210 (by decide) (by decide) (by decide) (by decide)
  unfold vecBlock
  rw [hL, show (mK G C).dmem = dK G C from rfl, e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The layout's heap bytes are off the frame, and the fragment frees nothing. -/
theorem layoutOffK : LayoutOff proveBuildLoc argsK (mK G C) := by
  intro d a0 hd hw
  have hL : proveBuildLoc.layout (mK G C) = rsp + 2432#64 := rfl
  rw [hL] at hw
  have h208 : (layWs.flatMap w).length = 208 := by rw [length_ws]; decide
  have h5040 : (plWs.flatMap w).length = 5040 := by rw [length_ws]; decide +kernel
  refine layoutAt_of (fun i hi ↦ (hw i (Nat.lt_of_lt_of_eq hi h208)).trans (k_lay i hi)) fun i hi ↦ ?_
  have hv := k_pl (G := G) (C := C) i hi
  have hin : InRange pl 5040 (pl + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_eq hi h5040)
  have hb := inRange_bound (by decide : pl.toNat = 0x214000) hin (by decide)
  refine (hd _ ⟨(pl, 5040), by decide, hin⟩ ?_ (fun hx ↦ ?_) (by rw [takenK]; exact fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil)).trans hv
  · rw [show (mK G C).dmem = dK G C from rfl, hv]
    rfl
  · have := inRange_bound (by decide : (0x100000#64 : BitVec 64).toNat = 0x100000) (rspK (G := G) (C := C) ▸ hx) (by decide)
    have e : proveBuildLoc.frameBytes = 2888 := rfl
    omega

omit [Host] in
theorem rowsK : BuildRows argsK where
  length := by show ProverAsm.Witness.LayoutBuild.pls.length = _; rw [ProverAsm.Witness.LayoutBuild.nColumns_210]; rfl
  lanes c h1 h2 := by
    show ProverAsm.Witness.LayoutBuild.pls.getD c none = none
    simp only [ProverAsm.Witness.LayoutBuild.pls, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
    split <;> rfl
  vars := ProverAsm.Witness.LayoutBuild.tableVarsB
  carve := ProverAsm.Witness.LayoutBuild.carveOkB
  window p h := by
    change ProverAsm.Witness.LayoutBuild.pls.getD 4 none = some p at h
    exact absurd (h.symm.trans (rfl : ProverAsm.Witness.LayoutBuild.pls.getD 4 none = none) : some p = none) (Option.some_ne_none _)
  counts i hi := by
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    decide
  counters i hi := absurd hi (Nat.not_lt_zero _)
  rows := ProverAsm.Witness.LayoutBuild.rowsFitB
  keccak := by decide

theorem argsInK (hF : HostFacts G C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : BuildIn (wrt B) (holdOfK G C) (S + 2888) S (mE G C) σC (mK G C) argsK where
  df := rfl
  align := by rw [rspK]; decide
  rt := rtPreK hF hS
  low := by rw [rspK]; decide
  top := by rw [rspK]; unfold NoWrap; decide
  stack _ := stackK h8 hS
  frame q hq := by
    have := fragK hq
    exact ⟨someK (by omega), fun ho ↦ by have := ownK ho; omega, WarmProve.got_byte hF (by omega)⟩
  offLive b hb := by
    have hb : b = (BitVec.ofNat 64 0x10000020, 0x80000) ∨ b = (BitVec.ofNat 64 0x10080030, 0x80000) := by simpa [σC] using hb
    have e : (Fragment.fragBase (mK G C)).toNat = 0xFFFF8 := (Fragment.fragBase_toNat (by rw [rspK]; decide)).trans (by rw [rspK]; decide)
    unfold Apart
    rw [e]
    rcases hb with rfl | rfl <;> decide
  liveIn := by
    show wordOf (dK G C) (off rsp 112) 8 = wordOf (dK G C) (off pg 16) 8
    rw [wordOf_ws (b := off rsp 112) k_fr1 14 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide), wordOf_ws (b := off pg 16) k_pg 2 1 (by decide) (by decide) (by decide) (by decide)]
  atStart := atK.atStart (rtK (B := 0) hF).2.1 fun b hb ↦ by rw [takenK] at hb; exact absurd hb List.not_mem_nil
  at_ _ d hd := at_ofK d (agreeK hd k_pg 24 (by rw [length_ws]; rfl) (by decide)) (agreeK hd k_ins 48 (List.length_replicate ..) (by decide))
    (agreeK hd k_ex 296 (by rw [length_ws]; decide) (by decide)) (agreeK hd k_bk 24 (by rw [length_ws]; rfl) (by decide))
    (agreeK hd k_lay 208 (by rw [length_ws]; decide +kernel) (by decide)) (agreeK hd k_pl 5040 (by rw [length_ws]; decide +kernel) (by decide))
  inputs p hp := by
    obtain ⟨r, hr, hx⟩ := hp
    have hb : ∀ r ∈ inRegsK, r = (rsp + 2432#64, 208) ∨ (0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018) := by decide
    rcases hb r hr with rfl | h
    · exact .inr hx
    · exact .inl (callerK hF hS (by have := inRange_bound rfl hx (by omega); omega))
  mine r hr := by
    rw [regionsK] at hr
    have hb : ∀ r ∈ ([(ex, 296), (bk, 24), (pg, 24), (ins, 48)] : List (BitVec 64 × Nat)), 0 < r.2 ∧ 0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018 := by decide
    obtain ⟨h0, h1, h2⟩ := hb r hr
    exact ⟨h0, by unfold NoWrap; omega, fun q hq ↦ callerK hF hS (by have := inRange_bound rfl hq (by omega); omega)⟩
  apart := by
    rw [regionsK]
    unfold Apart
    decide
  live b hb := by
    rw [takenK, traceK] at hb
    exact absurd hb List.not_mem_nil
  rows := rowsK
  shifts := ProverAsm.Witness.LayoutBuild.shiftsFitB
  placeWrap := by
    rw [placeK]
    exact noWrap_of (by decide)
  place p hp := by
    rw [placeK] at hp
    exact ⟨⟨_, by decide, hp⟩, callerK hF hS (by have := inRange_bound (by decide : pl.toNat = 0x214000) hp (by decide); omega)⟩
  layoutOff := layoutOffK

/-! ## The premises of the clause -/

/-- **What the clause on the build asks of the state at 118 holds at one state.** -/
theorem build_entry_placed (hF : HostFacts G C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    BuildPreHeld (wrt B) S σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) tbP (scK C) proveBuildLoc argsK (mK G C) ∧
      Wave0.Runtime.PoolPlacement σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (scK C) (mK G C).dmem ∧ TausFit argsK.layout := by
  have hP := placementK hF
  have F : StartFacts none (wrt B) σC σC σC (mE G C) (mE G C) (mK G C) tbP (C scratchDtpoffLabel) (S + 2888) 0 (fun _ ↦ False) 0 0 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (scK C) (S + 2888) S argsK :=
    ⟨baseK hF hS, ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩, (rtK (B := 0) hF).2.1, (tablesK hF).1, (tablesK hF).2, build_link hF, heldK hF hS, startK hF h8 hS, (heldK hF hS).toHeld, argsInK hF h8 hS, h8⟩
  exact ⟨⟨F.buildPre, by unfold BuildArgs.LanesHeld; decide⟩, hP, by unfold TausFit; decide +kernel⟩

end

/-! ## On the host -/

section
open Frozen.P05 ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost ProverAsm.Witness.Place ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The state at 118 on the host. -/
@[expose] def buildJ : MachineData := mK slotOf (startOf cellsAt)

/-- **All premises of the clause on the build hold together.** -/
theorem build_together : ∃ B Sw k, BuildMet (wrt B) Sw (B + 124488) k tbP cellJ offJ σC argsK buildJ := by
  obtain ⟨B, Sw, h1, h2, hl, ⟨k, hk⟩, hdk, -, hrc⟩ := library_together
  obtain ⟨hB, hP, hτ⟩ := build_entry_placed (B := B) (S := B + 124488) hostFacts2 (by omega) (by omega)
  exact ⟨B, Sw, k, code_at_prover hl, hk, premises_at_prover hl hrc hdk h2 (Nat.le_refl _), 1, 0, 0, _, rfl, rfl, hB, hP, hτ⟩

/-- **The clause on the build applies there**: the build reaches 2656 with the pool placed and `IN_TASK` clear, or it is at a stop. -/
theorem build_runs : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2656) ∧
    WordAt st.data.dmem (tbP + addrOf inTaskDtpoffLabel) 1 0 ∧ ∃ σ T p wp sc, Wave0.Runtime.PoolPlacement σ T p wp cellJ sc st.data.dmem) ∨ AtStop st) ⟨buildJ, Host.addrOf (k + 118)⟩ := by
  obtain ⟨_, _, k, h⟩ := build_together
  obtain ⟨T, p, wp, sc, hr⟩ := h.run fun _ ↦ p05_buildProgress_fixed
  exact ⟨k, h.2.1, hr.mono fun _ h ↦ h.imp (fun ⟨a1, σ', lines, _, a3, a4⟩ ↦ ⟨a1, a4, σ', T, p, wp, _, a3⟩) fun h ↦ h.elim (·.atStop) And.left⟩

end

end

#guard_axioms build_entry_placed
#guard_axioms build_together
#guard_axioms build_runs

end ProverAsm.Witness.ColdFill
