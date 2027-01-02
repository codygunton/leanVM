import ProverAsm.Witness.LaterCall
import ProverAsm.Witness.LinkPlaced
import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Runtime.LibcWitness.HoleLib
import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverX64V3Clmul.Shim.ProveJoin.Example.CallZone
import ProverEnd.ProveEntry
import ProverAsm.Heavy

/-!
# One process with two threads, before a call of the prover (x86-64)

The process is one on the model host of all pinned functions, with one model library beside them (`hostU`). The states are those of `ColdLib.host2`, which has the same labels and addresses and a library that is code. Its model `rtN` is the witness's runtime that also owns the bytes that no process maps, the hole and the lowest page.

- **`warm`**: between two calls, with a ready pool of two threads, the second one in the library's state;
- **`started`**, **`fresh`**: the process before its first call: nothing of the pool or of the count of threads is set;
- **`detected`**: `TOPOLOGY` says two threads and no pool is there, so the next dispatch sets up a pool with one worker.

**A model, not a real process.** This is the model host of the examples with two threads, where the one library is code. The second thread and the ready pool are in the library's state, not in what the library does: its contracts are those for code that one thread runs, `drain` runs all tasks on the caller's thread, and
`pthread_create` refuses each new thread. The library of the model of threads is not joined here. So nothing here shows that a first call gets a pool, nor what an execution comes to, and nothing may use where the library's code stands.
-/

namespace ProverEnd.EntryTwo

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness.ImageWindows (proveLabels)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.ImageWindows (fixed_labels static_labels Inside fixed_inside static_inside idxAddr)
open ProverAsm.Witness.EntryLoaded (argR wInput nat_ofNat nat_add not_own)
open ProverAsm.Witness.FirstCall (mX dX dX_get)
open ProverAsm.Witness.LaterCall (mL dL memL σL)
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Shim.ExecuteJoin
open ProverX64V3Clmul.Shim.ProveJoin.Example

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- The places of the host's GOT slots and of its thread-locals. -/
abbrev G2 : Label → Nat := Place.All.slotOf
@[inherit_doc G2] abbrev C2 : Label → Nat := PlaceCells.startOf Place.All.cellsAt

/-! ## The library -/

/-- **The model of the library**: the witness's, with 1712 bytes of stack for its functions, which also owns the bytes that no process maps. -/
def rtN : ProverAsm.Runtime.Runtime := (wrt (400 + 1312)).unmapped NoByte

/-- **The calling thread.** -/
def thr : Thread := ⟨rtN, tbP, C2 scratchDtpoffLabel, 0x20000⟩

/-- **The host of the calls**: the program of `host2` beside the library of `Witness/ModelLibrary.lean`, which does what its contracts allow for this runtime. -/
@[reducible] noncomputable def hostU : Host := hostM rtN tbP fun _ _ ↦ True

/-- **The library answers as its contracts say, and the runtime's code is there.** -/
theorem library : @Library hostU thr :=
  @Library.mk hostU thr (answersM _) (codeM (rt := rtN) (current2 (400 + 1312)) (fun _ ↦ trivial) (ownFixed_unmapped (DrainWalk.ownFixed_witness (400 + 1312))) (Sl := 400) (lib := 0) (Sc := 400 + 416) (by decide) (by decide) (Nat.le_refl _) (by
    unfold ProverAsm.Runtime.Spawn.StackLeft ProverAsm.Runtime.Spawn.threadStack
    decide) _) (getenvM _ _)

/-- **There is an execution from each state.** -/
theorem trace_U (s : MachineState) : ∃ r, @ProverX64V3Clmul.DispKit.Trace hostU r ∧ r 0 = s := traceM (erase_unmapped wrt_erase) (errno_unmapped wrt_errno) (fun _ ⟨t, h⟩ ↦ ⟨t, h, trivial⟩) (fun _ _ _ ↦ trivial) s

/-- **No process maps those bytes**, in each state of the model. -/
theorem noProcessBytes : NoProcessBytes thr := fun _ h ↦ fixes_unmapped h

/-! ## The place of the prover's data -/

private theorem windows_all : LaterCall.InWindows := fun l hl ↦ windows2 l hl

/-- The GOT slots are above the lowest page. -/
theorem slots_high : ∀ l ∈ slotLabels, 4096 ≤ G2 l := by decide +kernel

/-- **The prover's data is above the lowest page and below `0x31000000`.** -/
theorem image_at {q : BitVec 64} (h : ProverAsm.Statement.TranscriptTier.InRegions (imageRegions pinnedImage tbP) q) : 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 := by
  have hX := windows_all
  have W := LaterCall.windowsL hostFacts2 hX
  have hn := LaterCall.few_windows
  obtain ⟨r, hr, hq⟩ := h
  have key : ∀ l ∈ ImageWindows.labels entryImage, Inside (idxAddr LaterCall.windowLabels) (fun _ ↦ 0x4000) l r → 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 := fun l hl ⟨B, e, h1, h2⟩ ↦ by
    have hx : LaterCall.windowLabels.idxOf l < LaterCall.windowLabels.length := List.idxOf_lt_length_of_mem (LaterCall.window_labels hl)
    have h2 : B + r.2 ≤ idxAddr LaterCall.windowLabels l + 0x4000 := h2
    unfold idxAddr at h1 h2
    rw [e] at hq
    have := rgN hq (by omega)
    omega
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · rcases fixed_inside W LaterCall.fitsL hr with ⟨l, hl, h⟩ | ⟨l, hl, rfl⟩
      · exact key l (fixed_labels hl) h
      · have hl' : l ∈ slotLabels := by
          refine List.mem_append_left _ ?_
          rcases List.mem_append.1 hl with hl | hl
          · exact List.mem_append_left _ ((List.append_nil proveImageAll.got) ▸ hl)
          · exact List.mem_append_right _ ((List.append_nil proveImageAll.weak) ▸ hl)
        obtain ⟨e, -, h2⟩ := hostFacts2.slot l hl'
        have h3 : 4096 ≤ Place.All.slotOf l := slots_high l hl'
        dsimp only at hq
        rw [e] at hq
        have := rgN hq (by omega)
        omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact key s.1 (static_labels hs) (static_inside W LaterCall.fitsL hs)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    obtain ⟨A, e, h1, h2⟩ := EntryProve.cell_at hostFacts2 (List.mem_map.2 ⟨c, (List.append_nil proveImageAll.locals) ▸ hc, rfl⟩)
    rw [e] at hq
    have := rgN hq (by omega)
    omega

theorem got_at {q : BitVec 64} (h : ¬ GotApart q 1) : 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 := by
  unfold GotApart at h
  push Not at h
  obtain ⟨l, hl, i, hi, h⟩ := h
  rw [← ProverAsm.Runtime.BarFix.one h]
  obtain ⟨e, -, h2⟩ := hostFacts2.slot l (List.mem_append_right _ hl)
  have h3 : 4096 ≤ Place.All.slotOf l := slots_high l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

theorem file_at {q : BitVec 64} (h : thr.file q) : 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 := h.elim image_at got_at

/-- **The linker's placement.** -/
theorem placement : ProvePlacement thr := by
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := cold_entry (Sl := 400) (by decide)
  obtain ⟨_, _, _, _, hP, -⟩ := written_state 0 0 0 0 0
  refine ⟨⟨?_, hP.positive, hP.aligned⟩, { h.link with claim := claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2 }, h.secs⟩
  exact hP.link

theorem loaded : CodeLoaded := fun f hf ↦ (List.mem_append.1 hf).elim (list2 f) (more2 f)

theorem allPlaced : AllPlaced := ⟨list2, more2⟩

/-! ## Before the first call -/

/-- The bytes of `d` from 4096 to `0x40001000`. -/
def cut (d : DataMem) : DataMem := writeBytes ∅ 0x1000#64 (fun i ↦ (d.get? (BitVec.ofNat 64 (0x1000 + i))).getD 0) (0x40001000 - 0x1000)

theorem cut_get (d : DataMem) (hd : ∀ p : BitVec 64, p.toNat < 0x40001000 → (d.get? p).isSome) (p : BitVec 64) : (cut d).get? p = if 4096 ≤ p.toNat ∧ p.toNat < 0x40001000 then d.get? p else none := by
  have hp := p.isLt
  rw [cut, get?_writeBytes _ _ _ _ _ (by decide)]
  have e0 : (0x1000#64).toNat = 4096 := rfl
  by_cases h : 4096 ≤ p.toNat ∧ p.toNat < 0x40001000
  · have e1 : (p - 0x1000#64).toNat = p.toNat - 4096 := by rw [BitVec.toNat_sub, e0]; omega
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hd p h.2)
    rw [ite_eq_left (by omega), ite_eq_left h, e1, show 0x1000 + (p.toNat - 4096) = p.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq, hv]
    rfl
  · have e1 : ¬ (p - 0x1000#64).toNat < 0x40001000 - 0x1000 := by rw [BitVec.toNat_sub, e0]; omega
    rw [ite_eq_right e1, ite_eq_right h, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

private theorem dX_some (p : BitVec 64) (h : p.toNat < 0x40001000) : ((dX G2 C2).get? p).isSome := by
  rw [dX_get, ite_eq_left h]
  rfl

/-- **The process before its first call**: the loaded image, with nothing in the lowest page. -/
def mN : MachineData := { mX G2 C2 with dmem := cut (dX G2 C2) }

theorem mN_get (p : BitVec 64) : mN.dmem.get? p = if 4096 ≤ p.toNat ∧ p.toNat < 0x40001000 then (dX G2 C2).get? p else none := cut_get _ dX_some p

theorem mN_same {p : BitVec 64} (h : 4096 ≤ p.toNat ∧ p.toNat < 0x31000000) : mN.dmem.get? p = (dX G2 C2).get? p := by
  rw [mN_get, ite_eq_left ⟨h.1, by omega⟩]

/-- The library's state: that of the witness, with the bytes that no process maps. -/
def σN : RtState := σ0.addOwn NoByte

private theorem none_mN : NoneOf NoByte mN.dmem := fun q hq ↦ by
  rw [mN_get, ite_eq_right]
  unfold NoByte InHole at hq
  omega

private theorem low_onces : ∀ o ∈ pinnedImage.onces, o.1 ∈ proveLabels ∧ o.2 + 4 ≤ 0x4000 := by decide +kernel

private theorem label_low {l : Label} (hl : l ∈ proveLabels) {o : Nat} (ho : o < 0x4000) : 4096 ≤ (addrOf l + BitVec.ofNat 64 o).toNat ∧ (addrOf l + BitVec.ofNat 64 o).toNat < 0x31000000 := by
  have hx := List.idxOf_lt_length_of_mem hl
  have hn := hostFacts2.few
  rw [hostFacts2.data l hl]
  unfold idxAddr
  rw [nat_add (by omega)]
  omega

private theorem rt_first : RtAt (wrt (400 + 1312)) σ0 mN.dmem := by
  obtain ⟨-, hi, hl, -, hg, -⟩ := (inputF (k := 0) (B := 400 + 1312) hostFacts2).rt
  refine ⟨(wrt (400 + 1312)).inv_frame _ _ _ hi fun q hq ↦ mN_same ?_, ⟨fun _ h ↦ (nomatch h), hl.2.1, fun _ h ↦ nomatch h⟩, fun l h ↦ ⟨(hg.1 l h).1.of_agree fun i hi ↦ mN_same ?_, (hg.1 l h).2⟩, hg.2⟩
  · have : ¬ (q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) := fun h ↦ not_own h hq
    omega
  · exact got_at fun hn ↦ hn l h i hi (by unfold InRange; simp)

/-- **The process starts**: the premises of the end statements on it. -/
theorem started : Started thr σN mN := by
  have hX := windows_all
  have I := loadedF hostFacts2 hX
  rw [← stack_eqF (G := G2) (C := C2) (k := 0) (B := 64)] at I
  have hR := rtAt_unmapped rt_first none_mN
  have same : ∀ r ∈ pinnedImage.fixed, ∀ q, InRange r.1 r.2 q → mN.dmem.get? q = (dX G2 C2).get? q := fun r hr q hq ↦
    mN_same (image_at ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩)
  have cell : ∀ {c : Label × Nat}, c ∈ proveImageAll.locals → ∀ i < c.2, mN.dmem.get? (tbP + addrOf c.1 + BitVec.ofNat 64 i) = (dX G2 C2).get? (tbP + addrOf c.1 + BitVec.ofNat 64 i) := fun {c} hc i hi ↦
    mN_same (image_at ⟨(tbP + addrOf c.1, c.2), List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_append_left _ hc, rfl⟩), ProverAsm.Runtime.inRange_add hi⟩)
  have lab : ∀ {l : Label}, l ∈ proveLabels → ∀ i < 0x4000, mN.dmem.get? (addrOf l + BitVec.ofNat 64 i) = (dX G2 C2).get? (addrOf l + BitVec.ofNat 64 i) := fun hl i hi ↦ mN_same (label_low hl hi)
  have off : ∀ q, ProverAsm.Statement.TranscriptTier.InRegions (imageRegions pinnedImage tbP) q → ¬ σN.own q := fun q ⟨r, hr, hq⟩ ho ↦ by
    have h := (List.mem_append.1 hr).elim (fun hr ↦ (I.held.held r hr).2 q hq) fun hr ↦ (I.held.cells r hr).2 q hq
    refine ho.elim h.1 fun hn ↦ ?_
    have := image_at ⟨r, hr, hq⟩
    unfold NoByte InHole at hn
    omega
  have F := I.first
  have hs := proveImageAll_statics.hooks
  have cell8 : ∀ {c : Label × Nat}, c ∈ proveImageAll.locals → ∀ {o n v : Nat}, o + n ≤ c.2 → ProverAsm.Runtime.WordAt (dX G2 C2) (tbP + addrOf c.1 + BitVec.ofNat 64 o) n v →
      ProverAsm.Runtime.WordAt mN.dmem (tbP + addrOf c.1 + BitVec.ofNat 64 o) n v := fun {c} hc {o n v} hn h ↦ h.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact cell hc _ (by omega)
  have cell0 : ∀ {c : Label × Nat}, c ∈ proveImageAll.locals → ∀ {n v : Nat}, n ≤ c.2 → ProverAsm.Runtime.WordAt (dX G2 C2) (tbP + addrOf c.1) n v → ProverAsm.Runtime.WordAt mN.dmem (tbP + addrOf c.1) n v :=
    fun {c} hc {n v} hn h ↦ h.of_agree fun i hi ↦ cell hc _ (by omega)
  have lab0 : ∀ {l : Label}, l ∈ proveLabels → ∀ {n v : Nat}, n ≤ 0x4000 → ProverAsm.Runtime.WordAt (dX G2 C2) (addrOf l) n v → ProverAsm.Runtime.WordAt mN.dmem (addrOf l) n v := fun {l} hl {n v} hn h ↦
    h.of_agree fun i hi ↦ lab hl _ (by omega)
  have ready : ∀ s ∈ readyStatics, s.1 ∈ proveLabels := fun s h ↦ static_labels (proveImageAll_statics.statics s h)
  exact {
    file := I.file.of_same same
    loader := I.loader.of_same (m' := mN) same
    there := fun r hr i hi ↦ by
      have h := image_at ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩
      rw [mN_same h]
      exact dX_some _ (by omega)
    apart := fun q hq ↦ ⟨off q hq, fun _ h ↦ nomatch h⟩
    fresh := {
      once := fun o ho ↦ (F.once o ho).of_agree fun i hi ↦ by
        rw [ProverAsm.Runtime.add_ofNat_add]
        have := (low_onces o ho).2
        exact lab (low_onces o ho).1 _ (by omega)
      panic := lab0 (ready _ (by simp [readyStatics] : (globalPanicCountLabel, 8) ∈ readyStatics)) (by decide) F.panic
      std := by
        obtain ⟨s1, s2, s3, ⟨b, hb, s4⟩, s5⟩ := F.std
        have hm := ready _ (by simp [readyStatics] : (minStackDlsymLabel, 8) ∈ readyStatics)
        have hp := ready _ (by simp [readyStatics] : (spawnMinLabel, 8) ∈ readyStatics)
        exact ⟨lab0 (ready _ (by simp [readyStatics] : (envLockLabel, 12) ∈ readyStatics)) (by decide) s1,
          s2.imp (lab0 hm (by decide)) (.imp (lab0 hm (by decide)) (lab0 hm (by decide))), cell0 hs (by decide) s3, ⟨b, hb, cell8 (o := 8) (n := 1) hs (by decide) s4⟩,
          s5.imp (lab0 hp (by decide)) (lab0 hp (by decide))⟩
      random := by
        obtain ⟨⟨a, ha, r1⟩, ⟨b, hb, r2⟩, r3⟩ := F.random
        have hd := ready _ (by simp [readyStatics] : (hrkDevice, 8) ∈ readyStatics)
        exact ⟨⟨a, ha, lab0 (ready _ (by simp [readyStatics] : (hrkAvail, 1) ∈ readyStatics)) (by decide) r1⟩, ⟨b, hb, lab0 (ready _ (by simp [readyStatics] : (hrkInsecure, 1) ∈ readyStatics)) (by decide) r2⟩,
          r3.imp (lab0 hd (by decide)) (lab0 hd (by decide))⟩
      inTask := cell0 proveImageAll_statics.inTask (Nat.le_refl _) F.inTask
      worker := cell0 proveImageAll_statics.worker (Nat.le_refl _) F.worker }
    thread := by
      have hP := FirstCall.startX (G := G2) (C := C2) hostFacts2
      have hc := proveImageAll_statics.scratch
      have e : scratchCell tbP (C2 scratchDtpoffLabel) = tbP + addrOf scratchDtpoffLabel := by
        unfold scratchCell
        rw [(hostFacts2.cell _ hc).1]
      obtain ⟨w0, w1, w2, ⟨len, w3, hl⟩, ⟨s, w4, h4⟩, h5, h6, -, h8, h9⟩ := hP.scratch
      refine ⟨?_, hP.main, hP.workers⟩
      show ScratchAt mN.dmem (scratchCell tbP (C2 scratchDtpoffLabel)) scratchEmpty
      rw [e] at w0 w1 w2 w3 w4 h8 h9 ⊢
      refine ⟨cell0 hc (by decide) w0, cell8 (o := 8) hc (by decide) w1, cell8 (o := 16) hc (by decide) w2, ⟨len, cell8 (o := 24) hc (by decide) w3, hl⟩, ⟨s, cell8 (o := 32) hc (by decide) w4, h4⟩, h5, h6,
        fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ ?_, h9⟩
      rw [cell hc i hi]
      exact h8 i hi
    hole := fun q hq ↦ by rw [none_mN q (.inl hq)]; rfl
    library := hR }

/-- **The state before the first call has room for a call.** -/
theorem fresh : Base thr σN thr.file mN 4096 where
  inv := inv_start placement.toPlacement started
  there q h1 h2 := by
    rw [mN_get, ite_eq_left ⟨h1, h2⟩]
    exact dX_some q h2
  kept q hq := by
    have h := file_at hq
    refine ⟨h.1, h.2, fun ho ↦ ?_⟩
    rcases hq with hq | hq
    · exact (started.apart q hq).1 ho
    · unfold GotApart at hq
      push Not at hq
      obtain ⟨l, hl, i, hi, hx⟩ := hq
      exact (started.library.2.2.1 l hl).2.2 i hi (ProverAsm.Runtime.BarFix.one hx ▸ ho)
  own q hq := by
    rcases hq with hq | hq | hq
    · have : ¬ (q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) := fun h ↦ not_own h hq
      exact .inl (by omega)
    · exact .inr hq
    · exact .inl (by omega)
  live := fun _ h ↦ nomatch h

theorem fresh_pool : PoolUninit mN.dmem ∧ ProverAsm.Runtime.WordAt mN.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 :=
  ⟨started.fresh.once (poolLabel, 8) (by decide +kernel), started.fresh.once (topologyLabel, 16) (by decide +kernel)⟩

/-! ## Two threads detected, no pool -/

/-- `d` with two threads in `TOPOLOGY`, both on the same kind of core. -/
def withTwo (d : DataMem) : DataMem := writeBytes d (addrOf topologyLabel) (fun i ↦ if i = 0 then 2 else 0) 24

/-- **The state of `fresh` with the processors counted.** -/
def mT : MachineData := { mN with dmem := withTwo mN.dmem }

private theorem topo_static : ((topologyLabel, 24) : Label × Nat) ∈ proveImageAll.statics := by decide +kernel

private theorem mT_get (q : BitVec 64) : mT.dmem.get? q = if (q - addrOf topologyLabel).toNat < 24 then some (if (q - addrOf topologyLabel).toNat = 0 then 2 else 0) else mN.dmem.get? q :=
  get?_writeBytes _ _ _ _ _ (show 24 ≤ 2 ^ 64 by decide)

private theorem mT_same {q : BitVec 64} (h : ¬ InRange (addrOf topologyLabel) 24 q) : mT.dmem.get? q = mN.dmem.get? q := by rw [mT_get, ite_eq_right (show ¬ (q - addrOf topologyLabel).toNat < 24 from h)]

private theorem topo_at {q : BitVec 64} (h : InRange (addrOf topologyLabel) 24 q) : 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  have h1 := WarmProve.static_rg hostFacts2 topo_static h
  have h2 := WarmProve.static_at hostFacts2 topo_static
  dsimp only at h1 h2
  omega

private theorem mT_some (q : BitVec 64) : (mT.dmem.get? q).isSome = (mN.dmem.get? q).isSome := by
  by_cases h : InRange (addrOf topologyLabel) 24 q
  · have h1 := topo_at h
    have h2 := fresh.there q (by omega) (by omega)
    rw [mT_get, ite_eq_left (show (q - addrOf topologyLabel).toNat < 24 from h), h2]
    rfl
  · rw [mT_same h]

theorem two_detected : TopologyAt 2 mT.dmem := by
  have at_ : ∀ k < 24, mT.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 k) = some (if k = 0 then 2 else 0) := fun k hk ↦ by
    have e : (addrOf topologyLabel + BitVec.ofNat 64 k - addrOf topologyLabel).toNat = k := by bv_omega
    rw [mT_get, e, ite_eq_left hk]
  refine ⟨2, 0, wordAt_of_digits (by decide) fun i hi ↦ ?_, wordAt_of_digits (by decide) fun i hi ↦ ?_, wordAt_of_digits (by decide) fun i hi ↦ ?_, rfl, by decide⟩
  · rw [at_ i (by omega)]
    have : ∀ i < 8, some (if i = 0 then (2 : UInt8) else 0) = some (UInt8.ofNat (2 / 256 ^ i)) := by decide
    exact this i hi
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add, at_ (8 + i) (by omega), ite_eq_right (by omega), Nat.zero_div]
    rfl
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add, at_ (16 + i) (by omega), ite_eq_right (by omega), Nat.zero_div]
    rfl

theorem no_pool : PoolUninit mT.dmem := fresh_pool.1.of_agree fun i hi ↦ mT_same fun h ↦ by
  have hp : ((poolLabel, 16) : Label × Nat) ∈ proveImageAll.statics := by decide +kernel
  have h1 : InRange (addrOf poolLabel) 16 (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  exact absurd (WarmProve.static_one hostFacts2 hp topo_static h1 h) (by decide)

/-- **The process with two threads detected and no pool.** -/
theorem detected : Base thr σN thr.file mT 4096 := by
  obtain ⟨⟨hi, hl, hg⟩, M, t, K, hK⟩ := fresh.inv
  have keep : ∀ q, thr.file q → 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 ∧ ¬ σN.own q := fresh.kept
  have hlk : LinkOk proveImageAll := (LaterCall.linkL hostFacts2 windows_all).of_sub proveAll_sub_entry
  have hlx : LinkOk entryImage := LaterCall.linkL hostFacts2 windows_all
  have tw : (addrOf topologyLabel, 24) ∈ proveImageAll.writable := List.mem_map.2 ⟨_, topo_static, rfl⟩
  have twx : (addrOf topologyLabel, 24) ∈ entryImage.writable := proveAll_sub_entry.writable tw
  have own : ∀ q, σN.own q → ¬ InRange (addrOf topologyLabel) 24 q := fun q ho hx ↦ ((K.image _ (List.mem_append_left _ (List.mem_append_right _ tw))).2 q hx).1 ho
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (addrOf topologyLabel) 24 (gotAddr l + BitVec.ofNat 64 i) := fun l h i hi hx ↦ by
    have h1 := topo_at hx
    obtain ⟨e, -, h2⟩ := hostFacts2.slot l (List.mem_append_right _ h)
    rw [e, nat_add (by omega)] at h1
    omega
  have hla : LiveApart σN mT.dmem := ⟨hl.1, hl.2.1, fun _ h ↦ nomatch h⟩
  have thread : ∀ q, OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C2 scratchDtpoffLabel) q → ¬ InRange (addrOf topologyLabel) 24 q := fun q hq hx ↦ by
    have h1 := topo_at hx
    obtain ⟨c, hc, hin⟩ := ownThread_cell proveImageAll_statics K.loader.scratch hq
    obtain ⟨A, e, h3, h4⟩ := EntryProve.cell_at hostFacts2 hc
    rw [e] at hin
    have := rgN hin (by omega)
    omega
  have table : ∀ q, ProverX64V3Clmul.Hints.TableMem t q → ¬ InRange (addrOf topologyLabel) 24 q := fun q hq hx ↦ by
    rcases hq with hq | ⟨g, rfl, b, hb, hq⟩
    · exact absurd (WarmProve.static_one hostFacts2 (by decide +kernel : ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ∈ proveImageAll.statics) topo_static hq hx) (by decide)
    · obtain ⟨-, -, -, -, -, hT⟩ := id K.table
      exact nomatch (hT.2.2.1 b hb).1
  have tab : ∀ q, ProverX64V3Clmul.Hints.TableMem t q → (mN.dmem.get? q).isSome ∧ ¬ σN.own q ∧ GotApart q 1 := fun q hq ↦ by
    rcases table_facts (tb := tbP) K.table hq with ⟨r, hr, hx⟩ | ⟨b, hb, -⟩
    · have hr' : r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP := by simp only [List.mem_append] at hr ⊢; tauto
      obtain ⟨h1, h2⟩ := K.image r hr'
      refine ⟨ProverAsm.Runtime.BarFix.mapped h1 hx, (h2 q hx).1, fun l hl i hi hin ↦ ?_⟩
      obtain rfl := ProverAsm.Runtime.BarFix.one hin
      rcases hq with hq | ⟨g, rfl, b, hb, hq⟩
      · have h3 := WarmProve.static_rg hostFacts2 (by decide +kernel : ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ∈ proveImageAll.statics) hq
        have h4 := WarmProve.static_at hostFacts2 (by decide +kernel : ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ∈ proveImageAll.statics)
        obtain ⟨e, -, h5⟩ := hostFacts2.slot l (List.mem_append_right _ hl)
        rw [e, nat_add (by omega)] at h3
        omega
      · obtain ⟨-, -, -, -, -, hT⟩ := id K.table
        exact nomatch (hT.2.2.1 b hb).1
    · exact nomatch hb
  have R := K.ready.detect (T := 2) (d' := mT.dmem)
    ⟨fun _ h ↦ (nomatch h), fun l hl hn q hq hx ↦ hn (congrArg Prod.fst (WarmProve.static_one hostFacts2 (proveImageAll_statics.statics l hl) topo_static hq hx)), thread⟩
    fresh_pool.2 (fun q hq ↦ (mT_some q).trans hq) (fun q hq ↦ mT_same hq) (by decide) two_detected fun b hb ↦ (gPow_live K.ready.tables hb)
  obtain ⟨t', ht, he, -⟩ := table_of_quiet (m := mN) (m' := mT) K.table tab
    ⟨⟨rfl, rfl⟩, hla, fun q hq ↦ mT_same (table q hq), fun q hq ↦ (tab q hq).2.1, fun _ h _ ↦ h, fun _ h ↦ .inl h⟩
  have fix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → mT.dmem.get? q = mN.dmem.get? q := fun r hr q hq ↦ mT_same fun hx ↦ hlk.off r hr _ tw q hq hx
  have fixE : ∀ r ∈ execOnly.fixed, ∀ q, InRange r.1 r.2 q → mT.dmem.get? q = mN.dmem.get? q := fun r hr q hq ↦ mT_same fun hx ↦ hlx.off r (execOnly_sub_entry.fixed hr) _ twx q hq hx
  have src : ∀ q, SrcByte σN mT q → SrcByte σN mN q := fun q hq ↦ hq.imp_right (.imp_left fun h ↦ by
    have := mT_some q
    revert h this
    cases mT.dmem.get? q <;> cases mN.dmem.get? q <;> simp)
  have up : ∀ q, M q ∨ ProverX64V3Clmul.Hints.TableMem t' q → M q ∨ ProverX64V3Clmul.Hints.TableMem t q := fun q ↦ .imp_right (he q).1
  have held : ∀ q, Bytes thr.tb σN M t' q → Bytes thr.tb σN M t q := fun q hq ↦ by
    rcases hq with ((h | ⟨b, hb, ⟨q', hq', hin⟩, hx⟩) | h) | h
    · exact .inl (.inl (.inl (up q h)))
    · exact .inl (.inl (.inr ⟨b, hb, ⟨q', up q' hq', hin⟩, hx⟩))
    · exact .inl (.inr h)
    · exact .inr h
  exact {
    inv := ⟨⟨rtN.inv_frame _ _ _ hi fun q hq ↦ mT_same (own q hq), hla, fun l h ↦ ⟨(hg.1 l h).1.of_agree fun i hi ↦ mT_same (got l h i hi), (hg.1 l h).2⟩, hg.2⟩, M, t', {
        ready := R
        safe := K.safe
        map := fun q hq ↦ (mT_some q).trans (K.map q hq)
        image := fun r hr ↦ ⟨fun i hi ↦ (mT_some _).trans ((K.image r hr).1 i hi), (K.image r hr).2⟩
        hole := fun q hq ↦ by
          have h1 := K.hole q hq
          have h2 := mT_some q
          revert h1 h2
          cases mT.dmem.get? q <;> cases mN.dmem.get? q <;> simp
        file := K.file.of_same fix
        loader := K.loader.of_same (m' := mT) fix
        execFile := K.execFile.of_same fixE
        table := ht
        tableApart := fun q hq hx ↦ K.tableApart q hq ((he q).1 hx)
        keys := K.keys
        objects := ⟨K.objects.1, fun q hq ↦ K.objects.2 q (src q hq)⟩ }, fun q hq ↦ hK q (held q hq)⟩
    there := fun q h1 h2 ↦ (mT_some q).trans (fresh.there q h1 h2)
    kept := fresh.kept
    own := fresh.own
    live := fresh.live }

/-! ## Between two calls, with a pool of two threads -/

section Warm
variable [ProverAsm.Runtime.LibcWitness.Two.End]

/-- The bytes that the process keeps. -/
def KW : BitVec 64 → Prop := Bytes tbP σL (memL G2 C2) none

/-- The thread with the witness's runtime itself. -/
def thr0 : Thread := { thr with rt := wrt (400 + 1312) }

private theorem prove_kept : KeptState σL tbP (C2 scratchDtpoffLabel) (memL G2 C2) none (mL G2 C2) := LaterCall.keptL hostFacts2 threads2 windows_all

omit [ProverAsm.Runtime.LibcWitness.Two.End] in
private theorem own_at {q : BitVec 64} (h : σL.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := (ProverAsm.Runtime.LibcWitness.Two.own2 (LaterCall.own_sub h)).1

omit [ProverAsm.Runtime.LibcWitness.Two.End] in
private theorem live_at {b : BitVec 64 × Nat} (hb : b ∈ σL.live) {q : BitVec 64} (h : InRange b.1 b.2 q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  have := LaterCall.live_atL hb h
  omega

private theorem kw_at {q : BitVec 64} (h : KW q) : 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 := by
  have img : ∀ {q}, ProverAsm.Statement.TranscriptTier.InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP) q → 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 := fun ⟨r, hr, hq⟩ ↦
    image_at ⟨r, append_sub (append_sub proveAll_sub_entry.fixed proveAll_sub_entry.writable) (proveAll_sub_entry.cells tbP) hr, hq⟩
  rcases h with (((h | h) | ⟨b, hb, -, h⟩) | h) | h | h
  · have := LaterCall.mem_atL hostFacts2 threads2 h
    omega
  · rcases table_facts (tb := tbP) prove_kept.table h with ⟨r, hr, hx⟩ | ⟨b, hb, hx⟩
    · exact img ⟨r, by simp only [List.mem_append] at hr ⊢; tauto, hx⟩
    · have := live_at hb hx
      omega
  · have := live_at hb h
    omega
  · exact img h
  · obtain ⟨r, hr, hq⟩ := h
    exact image_at ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (execOnly_sub_entry.readOnly hr))), hq⟩
  · exact got_at h

private theorem warm0 : Base thr0 σL KW (mL G2 C2) 0 := by
  have hr := LaterCall.rtL (G := G2) (C := C2) hostFacts2
  have K := prove_kept
  exact {
    inv := ⟨⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩, _, _, K, fun _ h ↦ h⟩
    there := fun q _ h ↦ LaterCall.dL_some h
    kept := fun q hq ↦ ⟨(kw_at hq).1, (kw_at hq).2, fun ho ↦ by
      rcases hq with hq | hq | hq
      · exact (K.kept hr.2.2.1 (.inl hq)).2 ho
      · exact (K.kept hr.2.2.1 (.inr hq)).2 ho
      · unfold GotApart at hq
        push Not at hq
        obtain ⟨l, hl, i, hi, hx⟩ := hq
        exact (hr.2.2.2.2.1.1 l hl).2.2 i hi (ProverAsm.Runtime.BarFix.one hx ▸ ho)⟩
    own := fun q hq ↦ .inl (by have := own_at hq; omega)
    live := fun b hb q hq ↦ by
      have := live_at hb hq
      omega }

/-- The library's state: the pool's second thread is there. -/
def σW : RtState := σL.addOwn NoByte

omit [ProverAsm.Runtime.LibcWitness.Two.End] in
theorem second_thread : σW.tls 1 ≠ 0 := LaterCall.tls_oneL

private theorem again : Again thr0.rt rtN σL σW (mL G2 C2).dmem where
  threads := ⟨rfl, rfl⟩
  live := rfl
  own _ h := h
  inv d' h h1 h2 _ := by
    have no : ∀ q, NoByte q → ¬ σL.own q := fun q hq ho ↦ by
      have := own_at ho
      unfold NoByte InHole at hq
      omega
    exact ⟨σL, rfl, (wrt (400 + 1312)).inv_frame _ _ _ h fun q hq ↦ h1 q hq fun hn ↦ no q hn hq, fun q hq ↦ h2 q hq (no q hq) (.inr hq)⟩

/-- **The memory of the process**, with nothing in the lowest page. -/
noncomputable def mR : MachineData := { mL G2 C2 with dmem := cut (dL G2 C2) }

private theorem mR_get (p : BitVec 64) : mR.dmem.get? p = if 4096 ≤ p.toNat ∧ p.toNat < 0x40001000 then (dL G2 C2).get? p else none := cut_get _ (fun _ h ↦ LaterCall.dL_some h) p

/-- **The process between two calls, with a ready pool of two threads.** -/
theorem warm : Base thr σW KW mR 4096 := by
  have B := warm0
  obtain ⟨⟨hi, hl, hg⟩, M, t, K, hK⟩ := B.inv
  have same : ∀ q : BitVec 64, 4096 ≤ q.toNat → q.toNat < 0x31000000 → mR.dmem.get? q = (mL G2 C2).dmem.get? q := fun q h1 h2 ↦ by rw [mR_get, ite_eq_left ⟨h1, by omega⟩]; rfl
  have none_ : NoneOf NoByte mR.dmem := fun q hq ↦ by
    rw [mR_get, ite_eq_right]
    unfold NoByte InHole at hq
    omega
  have hr0 : RtAt (wrt (400 + 1312)) σL mR.dmem := by
    refine ⟨(wrt (400 + 1312)).inv_frame _ _ _ hi fun q hq ↦ same q (by have := own_at hq; omega) (by have := own_at hq; omega), ⟨hl.1, hl.2.1, fun b hb ↦ ⟨fun i hi ↦ ?_, (hl.2.2 b hb).2⟩⟩, fun l h ↦ ⟨(hg.1 l h).1.of_agree fun i hi ↦ ?_, (hg.1 l h).2⟩, hg.2⟩
    · have h1 := live_at hb (ProverAsm.Runtime.inRange_add hi)
      rw [same _ (by omega) (by omega)]
      exact (hl.2.2 b hb).1 i hi
    · have h1 := B.kept (gotAddr l + BitVec.ofNat 64 i) (show KW _ from Or.inr (Or.inr fun hn ↦ hn l h i hi (by unfold InRange; simp)))
      exact same _ h1.1 h1.2.1
  have hR := rtAt_unmapped hr0 none_
  have off : ∀ q, KW q → ¬ σW.own q := fun q hq ho ↦ ho.elim (B.kept q hq).2.2 fun hn ↦ by
    have := B.kept q hq
    unfold NoByte InHole at hn
    omega
  have hh : HoleUnmapped mR.dmem := fun q hq ↦ by rw [none_ q (.inl hq)]; rfl
  obtain ⟨t', h1, h2⟩ := K.keep (rt := rtN) (σ' := σW) (m' := mR) hl hg
    ⟨⟨⟨rfl, rfl⟩, hR.2.1, fun q hq ↦ same q (B.kept q (hK q (hq.imp_right .inl))).1 (B.kept q (hK q (hq.imp_right .inl))).2.1, fun q hq ↦ off q (hK q (hq.imp_right .inl)), fun _ h _ ↦ h, fun _ h ↦ .inl h⟩, hh, hR⟩
  exact {
    inv := ⟨hR, M, t', h1, fun q hq ↦ hK q (hq.imp_left (h2 q))⟩
    there := fun q h1 h2 ↦ by
      rw [mR_get, ite_eq_left ⟨h1, h2⟩]
      exact LaterCall.dL_some h2
    kept := fun q hq ↦ ⟨(B.kept q hq).1, (B.kept q hq).2.1, off q hq⟩
    own := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact B.own q hq
      · exact .inr hq
      · exact .inl (by omega)
    live := B.live }

/-- **Its pool has two threads and is ready.** -/
theorem warm_pool : TopologyAt 2 mR.dmem ∧ ¬ PoolUninit mR.dmem := by
  obtain ⟨_, hk⟩ := prove2
  obtain ⟨-, hT, hU, -⟩ := LaterCall.premisesL hostFacts2 threads2 windows_all hk
  have same : ∀ {l : Label}, l ∈ proveLabels → ∀ i < 0x4000, mR.dmem.get? (addrOf l + BitVec.ofNat 64 i) = (dL G2 C2).get? (addrOf l + BitVec.ofNat 64 i) := fun hl i hi ↦ by
    have := label_low hl hi
    rw [mR_get, ite_eq_left ⟨this.1, by omega⟩]
  refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦ same (static_labels topo_static) i (Nat.lt_of_lt_of_le hi (by decide)), fun hu ↦ hU (hu.of_agree fun i hi ↦ ?_)⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact (same (static_labels (by decide +kernel : ((poolLabel, 16) : Label × Nat) ∈ proveImageAll.statics)) _ (by omega)).symm

end Warm

end ProverEnd.EntryTwo

#guard_axioms ProverEnd.EntryTwo.library
#guard_axioms ProverEnd.EntryTwo.started
#guard_axioms ProverEnd.EntryTwo.fresh
#guard_axioms ProverEnd.EntryTwo.detected
#guard_axioms ProverEnd.EntryTwo.warm
#guard_axioms ProverEnd.EntryTwo.warm_pool
