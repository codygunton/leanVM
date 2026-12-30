module

public import ProverX64V3Clmul.Execute.ExecOnce.LaterCall
import ProverAsm.Contract.Prove.ReadyShared
import ProverAsm.Heavy

/-!
# A later call whose input is in a live `malloc` block (x86-64)

`LegalCall.later` asks that the call's objects are off the bytes that the process keeps (`KeptByte`), not off every live block.

- `withBlock σ c`: the runtime's state `σ` with one more live block `c`; `blockRt rt`: the runtime `rt` whose invariant says nothing of the live blocks;
- **`later_in_block`**: if a call meets the premises, then the same call with its input's area handed out as a live block `c` meets them too.

**It shows consistency only**: the premises do not exclude such a caller. `blockRt` is no real runtime, and no state with `KeptState` is given here.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- The runtime's state with one more live block. -/
def withBlock (σ : RtState) (c : BitVec 64 × Nat) : RtState := { σ with live := c :: σ.live }

/-- The runtime `rt`, its invariant for some list of live blocks. -/
def blockRt (rt : Runtime) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ l, rt.Inv { σ with live := l } d
  inv_frame _ _ _ := fun ⟨l, h⟩ he ↦ ⟨l, rt.inv_frame _ _ _ h he⟩
  inv_rec σ d := fun ⟨l, h⟩ ↦ rt.inv_rec { σ with live := l } d h
  inv_tls σ σ' d := fun ⟨l, h⟩ ⟨l', h'⟩ ↦ rt.inv_tls { σ with live := l } { σ' with live := l' } d h h'

/-- The call `b` in the state with one more live block. -/
def blockCall (b : ProverX64V3Clmul.Shim.Ctx) (c : BitVec 64 × Nat) : ProverX64V3Clmul.Shim.Ctx := { b with rt := blockRt b.rt, σ₀ := withBlock b.σ₀ c }

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t : Option GPowHdr} {c : BitVec 64 × Nat}

/-- **The premises of `LegalCall.later` allow an input in a live block.** `h`, `C`, `hobj`, `hx`: a call that meets them, `hx` the one of `KeptState.execOnlyAt`. `hR`: the input's area is
the range `c`, which is data memory (`hm`), as large as a block can be (`hs`), and in no live block (`hf`). Then the same call with `c` live meets them. -/
theorem later_in_block (h : KeptState b.σ₀ tb off M t b.m0) (C : ProveInput b x R)
    (hobj : ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q → ¬ KeptByte b.σ₀ tb M t q)
    (hx : ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q → ¬ InRegions execOnly.readOnly q) (hR : ∀ q, R q ↔ InRange c.1 c.2 q)
    (hm : Mapped b.m0.dmem c.1 c.2) (hs : c.1 ≠ 0 ∧ c.2 < 2 ^ 63 ∧ 0 < c.2 ∧ c.1.toNat + c.2 < 2 ^ 64) (hf : ∀ a ∈ b.σ₀.live, Apart c.1 c.2 a.1 a.2) :
    c ∈ (blockCall b c).σ₀.live ∧ (∀ q, R q → InRange c.1 c.2 q) ∧ KeptState (blockCall b c).σ₀ tb off M t (blockCall b c).m0 ∧ ProveInput (blockCall b c) x R ∧
      ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + (blockCall b c).S) 1 R (blockCall b c).buf (blockCall b c).cap (blockCall b c).m0 q →
        ¬ KeptByte (blockCall b c).σ₀ tb M t q := by
  obtain ⟨hst, hinv, ⟨l1, l2, l3⟩, hown, ⟨g1, g2, g3⟩, hgo⟩ := C.rt
  have hw : NoWrap c.1 c.2 := Nat.le_of_lt hs.2.2.2
  -- a byte of the block is one of the call's, so none that the process keeps
  have call : ∀ {q}, InRange c.1 c.2 q → CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q := fun hq ↦ .inl ((hR _).2 hq)
  have keep : ∀ {q}, InRange c.1 c.2 q → ¬ KeptByte b.σ₀ tb M t q := fun hq ↦ hobj _ (call hq)
  have stat : ∀ {q}, StatByte tb q → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q := fun hq ↦
    let ⟨r, hm, hx⟩ := stat_image hq
    ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩
  have hla : LiveApart (withBlock b.σ₀ c) b.m0.dmem := by
    refine ⟨fun a ha ↦ ?_, List.pairwise_cons.2 ⟨hf, l2⟩, fun a ha ↦ ?_⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact fun i hi ↦ (C.areas _ ((hR _).2 (inRange_add hi))).2.2.2
    · exact l1 a ha
    · exact ⟨hm, hw, hs⟩
    · exact l3 a ha
  have hn : ¬ Meets (fun p ↦ M p ∨ TableMem t p) c := fun ⟨q, hq, hin⟩ ↦ keep hin (.inl (.inl hq))
  have quiet : Quiet b.σ₀ (withBlock b.σ₀ c) b.m0.dmem b.m0.dmem fun q ↦ M q ∨ StatByte tb q := {
    threads := ⟨rfl, rfl⟩
    live := hla
    same := fun _ _ ↦ rfl
    own := fun q hq ↦ hq.elim (fun hq ↦ (h.safe q hq).1) fun hq ↦
      let ⟨r, hr, hx⟩ := stat hq
      ((h.image r hr).2 q hx).1
    keep := fun _ ha _ ↦ List.mem_cons_of_mem _ ha
    new := fun a ha ↦ (List.mem_cons.1 ha).symm.imp_right fun e ⟨q, hq, hin⟩ ↦ by
      subst e
      exact keep hin (hq.elim (fun hq ↦ .inl (.inl (.inl hq))) fun hq ↦ .inr (stat hq)) }
  refine ⟨List.mem_cons_self, fun q ↦ (hR q).1, ?_, ?_, fun q hq ↦ ?_⟩
  · exact {
      ready := h.ready.step quiet (fun _ ↦ Iff.rfl) rfl
      safe := h.safe
      map := h.map
      image := fun r hr ↦ ⟨(h.image r hr).1, fun q hq ↦ ⟨((h.image r hr).2 q hq).1, fun a ha hin ↦ by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact keep hin (.inr ⟨r, hr, hq⟩)
        · exact ((h.image r hr).2 q hq).2 a ha hin⟩⟩
      hole := h.hole
      file := h.file
      loader := h.loader
      execFile := h.execFile
      table := by
        obtain ⟨t1, t2, t3, t4, t5⟩ := h.table
        refine ⟨t1, t2, t3, t4, ?_⟩
        cases t with
        | none => exact t5
        | some g =>
          obtain ⟨w, a1, a2, a3, a4⟩ := t5
          exact ⟨w, a1, a2, fun a ha ↦ ⟨List.mem_cons_of_mem _ (a3 a ha).1, (a3 a ha).2⟩, a4⟩
      tableApart := h.tableApart
      keys := h.keys
      objects := ⟨h.objects.1, fun q hq ↦ by
        rcases hq with hq | hq | ⟨a, ha, hin⟩
        · exact h.objects.2 q (.inl hq)
        · exact h.objects.2 q (.inr (.inl hq))
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact hx q (call hin)
          · exact h.objects.2 q (.inr (.inr ⟨a, ha, hin⟩))⟩ }
  · exact {
      input := C.input
      output := C.output
      align := C.align
      df := C.df
      rt := ⟨hst, (⟨b.σ₀.live, hinv⟩ : ∃ l, b.rt.Inv { withBlock b.σ₀ c with live := l } b.m0.dmem), hla, hown, ⟨g1, fun a ha ↦ by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact fun l hl i hi hin ↦ C.got _ (.inl ((hR _).2 hin)) l hl i hi (by unfold InRange; simp)
        · exact g2 a ha, g3⟩, hgo⟩
      hole := C.hole
      areas := C.areas
      out := C.out
      buf := C.buf
      outWrap := C.outWrap
      empty := C.empty
      got := C.got
      live := fun a ha ↦ by
        rcases List.mem_cons.1 ha with rfl | ha
        · refine Fragment.apart_of_disjoint hs.2.2.1 (Nat.succ_pos _) hw ?_ fun q hq hq' ↦ (C.areas q ((hR q).2 hq)).2.2.1 (scratch_entry.2 hq')
          have h1 := hst.1
          have h2 := hst.2.1
          unfold NoWrap
          show (b.base - BitVec.ofNat 64 b.S).toNat + (b.S + ProverX64V3Clmul.Shim.frameSize + 8) ≤ 2 ^ 64
          rw [← stack_entry, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · exact C.live a ha }
  · rintro ((hk | ⟨a, ha, hmt, hin⟩) | hk)
    · exact hobj q hq (.inl (.inl hk))
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hn hmt
      · exact hobj q hq (.inl (.inr ⟨a, ha, hmt, hin⟩))
    · exact hobj q hq (.inr hk)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.later_in_block
