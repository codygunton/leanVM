module

public import ProverAsm.Runtime.X64.TlsStub
import all ProverAsm.Runtime.X64.TlsStub

/-!
# The entry and the end of the open `__tls_get_addr`

For each goal that the steps carry back (`Back`): the entry goes to the return of a caller that is not at `back`, or to
the open part.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

/-! ## The function -/

section
variable [Host] {Q G : MachineState → Prop} {N : Nat → Prop} {k : Nat} {m : MachineData} {tb : BitVec 64} {back : Int64}

/-- **The entry**, for both ways: to a caller that is not at `back`, or to the open part. -/
theorem head_back (hG : Back N G) (hp : (stub tb back).IsInfixAt Host.prog k) (hN : ∀ j < 11, N (k + j))
    (hlab : Kraken.label! openLabel = Host.addrOf (k + 9))
    (hidx : ∀ i < 8, (m.dmem.get? (reg m .rdi + 8#64 + BitVec.ofNat 64 i)).isSome)
    (hstk : ∀ i < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome)
    (h1 : retOf m ≠ back → ∀ v, G ⟨out m (result tb m) v m.dmem, retOf m⟩)
    (h2 : retOf m = back → ∀ v m', Cur m (result tb m) v (m.regs.get64 .rcx) (rspOf m) m.dmem m' →
      G ⟨m', Host.addrOf (k + 11)⟩) : G ⟨m, Host.addrOf k⟩ := by
  obtain ⟨h, hm, -⟩ := stub_parts hp
  unfold stubHead at h
  unfold stubMid at hm
  have lr : Mem.loadInt m.dmem (rspOf m) 8 = some (wordOf m.dmem (rspOf m) 8 : Int) := load_word hstk
  have li := load_word hidx
  have er : retOf m = .ofBitVec (BitVec.ofInt 64 (wordOf m.dmem (rspOf m) 8)) := by rw [retOf, lr, Option.getD_some]
  have ea : BitVec.ofInt 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) + tb = result tb m := by
    rw [result, BitVec.ofInt_natCast, BitVec.add_comm]
  generalize (wordOf m.dmem (rspOf m) 8 : Int) = R at lr er
  generalize (wordOf m.dmem (reg m .rdi + 8#64) 8 : Int) = w at li ea
  generalize result tb m = a at *
  have key : BitVec.ofInt 64 R + (-back).toBitVec = 0 ↔ retOf m = back := by
    rw [er, Int64.toBitVec_neg, ← BitVec.sub_eq_add_neg]
    constructor
    · intro h
      rw [show BitVec.ofInt 64 R = back.toBitVec from by simpa [h] using (BitVec.sub_add_cancel (BitVec.ofInt 64 R) back.toBitVec).symm,
        Int64.ofBitVec_toBitVec]
    · intro h
      rw [← h, Int64.toBitVec_ofBitVec, BitVec.sub_self]
      rfl
  have m0 := Cur.start m
  refine hG h.cons.1 (hN 0 (by decide)) into_label ?_
  refine hG h.cons.2.cons.1 (hN 1 (by decide)) (into_load c8 li) ?_
  have m1 := m0.rax (BitVec.ofInt 64 w)
  generalize rput m .rax (BitVec.ofInt 64 w) = s1 at m1 ⊢
  refine hG h.cons.2.cons.2.cons.1 (hN 2 (by decide)) (into_lea (Int64.toBitVec_ofBitVec tb)) ?_
  rw [m1.at_rax, ea]
  have m2 := m1.rax a
  generalize rput s1 .rax a = s2 at m2 ⊢
  refine hG h.cons.2.cons.2.cons.2.cons.1 (hN 3 (by decide)) (into_load c0 (y := R) (by
    rw [m2.mem, m2.at_rsp, BitVec.add_zero]; exact lr)) ?_
  have m3 := m2.rdi (BitVec.ofInt 64 R)
  generalize rput s2 .rdi (BitVec.ofInt 64 R) = s3 at m3 ⊢
  refine hG h.cons.2.cons.2.cons.2.cons.2.cons.1 (hN 4 (by decide)) (into_lea rfl) ?_
  rw [m3.at_rdi]
  have m4 := m3.rdi (BitVec.ofInt 64 R + (-back).toBitVec)
  generalize rput s3 .rdi (BitVec.ofInt 64 R + (-back).toBitVec) = s4 at m4 ⊢
  generalize BitVec.ofInt 64 R + (-back).toBitVec = x at key m4
  refine hG h.cons.2.cons.2.cons.2.cons.2.cons.2.cons.1 (hN 5 (by decide)) into_xchg ?_
  rw [m4.at_rdi, m4.at_rcx]
  have m5 := (m4.rcx x).rdi (m.regs.get64 .rcx)
  generalize rput (rput s4 .rcx x) .rdi (m.regs.get64 .rcx) = s5 at m5 ⊢
  refine hG h.cons.2.cons.2.cons.2.cons.2.cons.2.cons.2.cons.1 (hN 6 (by decide)) into_jrcxz ?_
  have e5 : s5.regs.get64 .rcx = x := m5.at_rcx
  by_cases hb : retOf m = back
  · rw [ite_eq_left (e5.trans (key.mpr hb)), hlab]
    refine hG hm.cons.1 (hN 9 (by decide)) into_label ?_
    refine hG hm.cons.2.cons.1 (hN 10 (by decide)) into_xchg ?_
    exact h2 hb x _ (by
      have := (m5.rcx (s5.regs.get64 .rdi)).rdi (s5.regs.get64 .rcx)
      rw [m5.at_rdi, m5.at_rcx] at this ⊢
      exact this)
  · rw [ite_eq_right fun h ↦ hb (key.mp (e5.symm.trans h))]
    refine hG h.cons.2.cons.2.cons.2.cons.2.cons.2.cons.2.cons.2.cons.1 (hN 7 (by decide)) into_xchg ?_
    have m6 := (m5.rcx (s5.regs.get64 .rdi)).rdi (s5.regs.get64 .rcx)
    generalize rput (rput s5 .rcx (s5.regs.get64 .rdi)) .rdi (s5.regs.get64 .rcx) = s6 at m6 ⊢
    rw [m5.at_rdi, m5.at_rcx] at m6
    have r6 : rspOf s6 = rspOf m := m6.at_rsp
    refine hG h.cons.2.cons.2.cons.2.cons.2.cons.2.cons.2.cons.2.cons.2.cons.1 (hN 8 (by decide))
      (into_ret (y := R) (by rw [m6.mem, r6]; exact lr)) ?_
    rw [← er, r6, (m6.rsp (rspOf m + 8#64)).eq (Cur.out m a x m.dmem)]
    exact h1 hb x

/-- The end of the open part. -/
theorem end_back (hG : Back N G) (hp : (stubEnd back).IsInfixAt Host.prog k) (hN : ∀ j < 2, N (k + j)) {a v : BitVec 64}
    {d : DataMem} {m' : MachineData} (hc : Cur m a v (m.regs.get64 .rcx) (rspOf m) d m')
    (h : G ⟨out m a v d, back⟩) : G ⟨m', Host.addrOf k⟩ := by
  unfold stubEnd at hp
  refine hG hp.cons.1 (hN 0 (by decide)) (into_lea c8) ?_
  refine hG hp.cons.2.cons.1 (hN 1 (by decide)) into_jmp ?_
  rw [show m'.regs.get64 .rsp = rspOf m from hc.at_rsp, (hc.rsp (rspOf m + 8#64)).eq (Cur.out m a v d)]
  exact h

end

end ProverAsm.Runtime.TlsRun
