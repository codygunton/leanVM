module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Transcript.X64Tier.Grind.DispatchSite
import ProverAsm.Heavy

/-!
# Static addresses that the rows take as premises, from the image's link

A dispatch sets the calling thread's byte `IN_TASK` and clears it again, so its rows ask that this byte is none of those that the pool's code reads. And they ask that the statics
are off the runtime's GOT slots. Here both follow from the image:

- `ImageLink.inTask_statics`: `IN_TASK` is in none of `TOPOLOGY`, `POOL` and the thread's `WORKER_ID` (`DispatchStatics`). This is the premise of C12.13;
- `ImageLink.inTask_threadRo`: it is none of the words that only the threads' code reads (`ThreadRo`), a premise of C3.06 and C3.07;
- `LinkOk.staticsGot`: `StaticsGot`, the other one.

`ImageLink` has two parts. `LinkOk` speaks of the linked file's addresses only. The other fields say where the thread's block is; the process has to give them.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Kraken.Labels] {I : Image} {tb : BitVec 64}

/-- `IN_TASK` of the thread at `tb` is in nothing that the program only reads, and in no static. -/
private theorem inTask_off (h : ImageLink I tb) (hS : HasStatics I) {r : BitVec 64 × Nat} (hr : r ∈ I.fixed ++ I.writable) :
    ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel) := fun hx ↦
  h.cellsOff r hr (tb + addrOf inTaskDtpoffLabel, 1) (List.mem_map.mpr ⟨_, hS.inTask, rfl⟩) _ hx (by simp [InRange])

/-- **`IN_TASK` is none of the statics that a dispatch reads**, the thread's own `WORKER_ID` among them. -/
theorem ImageLink.inTask_statics (h : ImageLink I tb) (hS : HasStatics I) :
    ¬ DispatchStatics (tb + addrOf workerIdDtpoffLabel) (tb + addrOf inTaskDtpoffLabel) := by
  have st : ∀ l ∈ readyStatics, ¬ InRange (addrOf l.1) l.2 (tb + addrOf inTaskDtpoffLabel) := fun l hl ↦
    inTask_off h hS (r := (addrOf l.1, l.2)) (List.mem_append_right _ (List.mem_map.mpr ⟨l, hS.statics l hl, rfl⟩))
  rintro (hx | hx | hx)
  · exact st (topologyLabel, 24) (by decide +kernel) (Nat.lt_trans hx (by decide))
  · exact st (poolLabel, 16) (by decide +kernel) (Nat.lt_trans hx (by decide))
  · exact h.cellsApart _ hS.worker _ hS.inTask (by decide +kernel) _ hx (by simp [InRange])

/-- **`IN_TASK` is none of the words that only the threads' code reads.** -/
theorem ImageLink.inTask_threadRo (h : ImageLink proveImageAll tb) : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) := by
  have off : ∀ r ∈ proveImageAll.fixed, ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel) := fun r hr ↦
    inTask_off h proveImageAll_statics (List.mem_append_left _ hr)
  have rd : ∀ l ∈ proveImageAll.reads, ¬ InRange (addrOf l.1) l.2 (tb + addrOf inTaskDtpoffLabel) := fun l hl ↦
    off (addrOf l.1, l.2) (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, hl, rfl⟩)))))
  rintro ((⟨l, hl, hx⟩ | hx | hx) | ⟨l, hl, hx⟩)
  · exact off (gotAddr l, 8) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨l, List.mem_append_left _ ((show ∀ l ∈ threadSyms, l ∈ proveImageAll.got by decide +kernel) l hl), rfl⟩))) hx
  · exact rd (startVtableLabel, 32) (by decide +kernel) hx
  · exact rd (handleVtableLabel, 40) (by decide +kernel) hx
  · exact off (addrOf l, 16) (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨l, (show ∀ l ∈ threadTlsIndexes, l ∈ proveImageAll.tls by decide +kernel) l hl, rfl⟩))) hx

/-- **The statics that a dispatch uses are off the runtime's GOT slots.** -/
theorem LinkOk.staticsGot (h : LinkOk I) (hS : HasStatics I) : ProverAsm.Transcript.X64Tier.Grind.StaticsGot := by
  have st : ∀ {l : Label × Nat} {n : Nat} {q : BitVec 64}, l ∈ I.statics → n ≤ l.2 → InRange (addrOf l.1) n q → GotApart q 1 :=
    fun {l n q} hl hn hq s hs i hi hx ↦ by
      have e : gotAddr s + BitVec.ofNat 64 i = q := by
        have h0 : (gotAddr s + BitVec.ofNat 64 i - q).toNat = 0 := Nat.lt_one_iff.mp hx
        rw [← BitVec.sub_add_cancel (gotAddr s + BitVec.ofNat 64 i) q, BitVec.eq_of_toNat_eq (y := 0#64) h0, BitVec.zero_add]
      exact h.got (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)) s hs i hi (e ▸ Nat.lt_of_lt_of_le hq hn)
  rintro q ((hq | hq | hq) | ⟨l, hl, hq⟩)
  · exact st (l := (topologyLabel, 24)) (hS.statics _ (by decide +kernel)) (by decide) hq
  · exact st (l := (poolLabel, 16)) (hS.statics _ (by decide +kernel)) (by decide) hq
  · exact st (l := (globalPanicCountLabel, 8)) (hS.statics _ (by decide +kernel)) (by decide) hq
  · exact st (hS.starts l hl) (Nat.le_refl _) hq

end

#guard_axioms ImageLink.inTask_statics
#guard_axioms ImageLink.inTask_threadRo
#guard_axioms LinkOk.staticsGot

end ProverAsm.Contract.Prove.EntryImage
