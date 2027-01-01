module

public import ProverX64V3Clmul.Whir.FnDisp.Entry
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverAsm.Commit.X64.Keep.Tail
import ProverAsm.Heavy

/-!
# A function of WHIR that dispatches: its code after the dispatch (x86-64)

After its dispatch the function walks on with a heap of its own, from the state `s` at the dispatch's end: its blocks are the ones it was given there (`gv`).

- `Since.tailOk`: what that walk finds. `Since.heap`: where it ends, against the function's entry.
-/

namespace ProverX64V3Clmul.Whir.FnDisp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.X64.FromCommitted (PoolByte)
open ProverX64V3Clmul.Whir.Open.HeapWalk (Fx Ok)

/-- **The walk after the dispatch**: entered at the state `s` of the dispatch's end, with the registers of the function's entry. -/
@[expose] public def tailFx (c : Fn) (F : Nat) (σ1 : RtState) (s : MachineData) (gv : List (BitVec 64 × Nat)) (Rd Wr : BitVec 64 → Prop) : Fx :=
  ⟨c.rt, σ1, { c.m with dmem := s.dmem }, c.S, F, Rd, Wr, gv⟩

public section

variable [Kraken.Labels] {c : Fn} {σ1 σ2 : RtState} {l : Nat → BitVec 64 × Nat} {s d : MachineData} {X St Rd Wr : BitVec 64 → Prop} {gv new : List (BitVec 64 × Nat)} {q : BitVec 64}

/-- What a function's own blocks at the dispatch's end are: new since the entry, and no worker's line. -/
@[expose] def Own (c : Fn) (σ1 : RtState) (l : Nat → BitVec 64 × Nat) (gv : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ gv, b ∈ σ1.live ∧ b ∉ c.σ.live ∧ ∀ i < c.T, b ≠ lineBlock (l i)

/-- A byte that no dispatch writes is none that the runtime may change after one. -/
theorem Since.not_base (P : Since c σ1 l s X) (hgv : Own c σ1 l gv) (hn : ¬ c.Disp q) (hm : (c.m.dmem.get? q).isSome) :
    ¬ HeapBase σ1 { c.m with dmem := s.dmem } gv q := by
  rintro (h | h | ⟨b, hb, h⟩)
  · exact hn (rt_disp (P.rtMem (.inl h)))
  · exact not_none_of_some (P.mapped hn hm) h
  · exact hn (rt_disp (P.new (hgv b hb).1 (hgv b hb).2.1 h))

/-- **What the walk after the dispatch finds**: it reads bytes of arguments, and GOT slots of the runtime. -/
theorem Since.tailOk (P : Since c σ1 l s X) (hc : c.Ok) (hX : ∀ q, X q → InRegions c.rw q ∧ (c.m.dmem.get? q).isSome) (hgv : Own c σ1 l gv) {F : Nat} (hF : F ≤ c.S) (h16 : F % 16 = 0)
    (hW : ∀ q, Wr q → X q) (hR : ∀ q, Rd q → ¬ X q ∧ ((∃ r ∈ c.rw ++ c.ro, InRange r.1 r.2 q ∧ (c.m.dmem.get? q).isSome) ∨ ∃ g ∈ runtimeSyms, InRange (gotAddr g) 8 q)) :
    Ok (tailFx c F σ1 s gv Rd Wr) := by
  have stk : ∀ {q}, scratchRet c.m c.S q → ¬ c.Disp q ∧ (c.m.dmem.get? q).isSome := fun hq ↦ ⟨hc.stk_disp hq, by
    obtain ⟨j, hj, e⟩ := off_of_inRange hq
    rw [e]; exact hc.rt.1.2.2 j hj⟩
  have one : ∀ {q}, GotApart q 1 → ∀ g ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr g + BitVec.ofNat 64 i := fun hq g hg i hi e ↦ hq g hg i hi (by rw [← e]; exact inRange_self (by decide))
  refine ⟨⟨hc.rt.1.1, hc.rt.1.2.1, fun i hi ↦ ?_⟩, hF, hc.rule.1, h16, fun q hq ↦ ?_, fun q hq hs ↦ ?_, fun q hq ↦ ?_⟩
  · have hs : scratchRet c.m c.S (rspOf c.m - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i) := inRange_ofNat hi (by have := hc.rt.1.1; have := hc.rt.1.2.1; omega)
    exact P.mapped (stk hs).1 (stk hs).2
  · rcases hq with hq | hq
    · have hq : scratchRet c.m c.S q := hq
      exact ⟨P.not_base hgv (stk hq).1 (stk hq).2, one (hc.stk_got hq)⟩
    · obtain ⟨⟨r, hr, hx⟩, hm⟩ := hX q (hW q hq)
      have hr := List.mem_append_left c.ro hr
      exact ⟨P.not_base hgv (hc.reg_disp hr hx hm) hm, one (hc.reg hr hx).2.2.1⟩
  · obtain ⟨⟨r, hr, hx⟩, -⟩ := hX q (hW q hq)
    exact (hc.reg (List.mem_append_left c.ro hr) hx).1 hs
  · obtain ⟨h1, h2⟩ := hR q hq
    rcases h2 with ⟨r, hr, hx, hm⟩ | ⟨g, hg, hx⟩
    · exact ⟨P.not_base hgv (hc.reg_disp hr hx hm) hm, fun hs ↦ hs.elim (fun hs ↦ (hc.reg hr hx).1 hs) fun hs ↦ h1 (hW q hs)⟩
    · obtain ⟨i, hi, rfl⟩ := off_of_inRange hx
      obtain ⟨⟨g1, -⟩, -, g3⟩ := P.rt.1.2.2.1 g hg
      refine ⟨?_, fun hs ↦ hs.elim (fun hs ↦ hc.rt.2.2.2.2.2 g hg i hi hs) fun hs ↦ h1 (hW _ hs)⟩
      rintro (h | h | ⟨b, hb, h⟩)
      · exact g3 i hi h
      · exact not_none_of_some (g1 i hi) h
      · exact P.rt.1.2.2.2.1 b (hgv b hb).1 g hg i hi h

/-- **The end of the walk after the dispatch, against the function's entry.** The blocks `new` are live there. -/
theorem Since.heap (P : Since c σ1 l s X) (hc : c.Ok) (hX : ∀ q, X q → InRegions c.rw q ∧ (c.m.dmem.get? q).isSome) (hgv : Own c σ1 l gv)
    (h : Heap c.rt σ1 { c.m with dmem := s.dmem } St gv new [] σ2 d) (hSt : ∀ q, St q → scratchRet c.m c.S q ∨ X q)
    (hret : ∀ q, scratchRet c.m c.S q → ¬ scratch c.m c.S q → d.dmem.get? q = s.dmem.get? q) : Since c σ2 l d X ∧ ∀ b ∈ new, b ∈ σ2.live := by
  have reg : ∀ {q}, InRegions gv q → c.Rt q := fun ⟨b, hb, h⟩ ↦ P.new (hgv b hb).1 (hgv b hb).2.1 h
  have pool : ∀ {q}, PoolByte c.T c.pool c.wp c.cell { c.sc with lines := l } s.dmem q → ¬ σ1.own q ∧ ¬ St q ∧ ¬ InRegions gv q := fun hq ↦ by
    obtain ⟨h1, h2, h3⟩ := P.poolByte hc hq
    refine ⟨fun ho ↦ h2 (P.rtMem (.inl ho)), fun hs ↦ (hSt _ hs).elim h1 fun hx ↦ h3 ?_, fun hg ↦ h2 (reg hg)⟩
    obtain ⟨⟨r, hr, hx⟩, -⟩ := hX _ hx
    exact ⟨r, List.mem_append_left _ hr, hx⟩
  have reads : ∀ {q}, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off s.dmem q → PoolByte c.T c.pool c.wp c.cell { c.sc with lines := l } s.dmem q := fun hq ↦ by
    rcases hq with (hq | hq | hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl (.inl (.inl hq)))
    · exact .inr (.inl (.inl (.inr (.inl hq))))
    · exact .inr (.inl (.inl (.inr (.inr hq))))
    · exact .inr (.inl (.inr (.inl hq)))
    · exact .inr (.inr (.inl hq))
  have hP := P.rt.2.2.1
  have tls : ∀ i < c.T, ∀ q, TlsByte { c.sc with lines := l } i q → ¬ InRegions gv q := fun i hi q hq ⟨b, hb, hx⟩ ↦
    (hP.1.2.2.2.1 i hi).2.2.2.2.2.2 q hq b (hgv b hb).1 hx
  have D := h.dispatchRt (sc := { c.sc with lines := l }) hP (fun q hq ↦ pool (reads hq)) (fun i hi _ hm ↦ (hgv _ hm).2.2 i hi rfl) tls (fun q hq ↦ (pool (.inl hq)).2.2)
    (fun i h0 hi hm ↦ by
      have hl := ((hP.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1
      have hin : InRange (σ1.thr i) threadBytes (σ1.thr i) := inRange_self (P.rt.1.2.1.2.2 _ hl).2.2.2.2.1
      have et := congrFun P.rt.2.2.2.2.2.2.2.2 i
      exact hc.rt_used (P.new hl (hgv _ hm).2.1 hin) (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl (by rw [← et]; exact hin)⟩⟩)))
    fun q hq ↦ pool (.inr (.inr (.inr hq)))
  have D : DispatchRt c.rt σ1 σ2 c.pool c.wp c.cell c.T { c.sc with lines := l } gv l s d := D
  have D' := P.rt.trans D (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) ⟨hc.rt.2.1, hc.rt.2.2.1, hc.rt.2.2.2.2.1⟩ hc.ready fun _ h ↦ (nomatch h)
  refine ⟨⟨ProverAsm.Commit.X64.Keep.dispatchRt_drop D' fun b hb ↦ ⟨.inl (hgv b hb).2.1, fun p hp ↦ P.new (hgv b hb).1 (hgv b hb).2.1 hp⟩, fun q hq hm ↦ ?_, fun q hq ↦ ?_⟩,
    fun b hb ↦ h.mem_live hb⟩
  · exact h.kept q (fun hx ↦ hq (hx.elim (fun hx ↦ P.rtMem (.inl hx)) reg)) (P.kept q hq hm)
  · have e : d.dmem.get? q = s.dmem.get? q := by
      by_cases hr : scratchRet c.m c.S q ∧ ¬ scratch c.m c.S q
      · exact hret q hr.1 hr.2
      · refine h.same q fun hx ↦ hq ?_
        rcases hx with (hx | hx | hx) | hx
        · exact .inl (.inr (rt_disp (P.rtMem (.inl hx))))
        · exact .inl (.inr (rt_disp (P.rtMem (.inr (.inl hx)))))
        · exact .inl (.inr (rt_disp (reg hx)))
        · exact (hSt q hx).imp (fun hx ↦ .inl (Classical.not_not.1 fun hn ↦ hr ⟨hx, hn⟩)) id
    exact e.trans (P.same q hq)

end

#guard_axioms Since.tailOk
#guard_axioms Since.heap

end ProverX64V3Clmul.Whir.FnDisp
