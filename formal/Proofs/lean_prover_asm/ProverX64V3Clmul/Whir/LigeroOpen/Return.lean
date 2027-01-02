module

public import ProverX64V3Clmul.Whir.LigeroOpen.Walk
public import ProverX64V3Clmul.Whir.LigeroOpen.Tail
public import ProverAsm.Whir.Rec.Kit.Step
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: what its return gives its caller

`At27`: the machine after the call of `rows`, seen from the entry (`CallKept`) and as the start of the second part's walk. `open_post`: what that walk returns with (`Left`) is the contract's `OpenPost`; `open_rest`: from `At27` to
the return, or a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.Whir.Open (Has OpenArgs OpenPre OpenPost)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Whir.JoinBytes (JoinSpec)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (EsAt VecEAt VecBytesAt)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- **After the call of `rows`**, for the call entered at `m` with `S` bytes of stack: the walk's view has all but the lowest 288 bytes of them, which stand for the `ProverState` of `CallKept`.

- `home`, `kept`: what the entry gives, and what the call has left since; the two blocks, rows and positions, are held.
- `eq`: the second part is a call of its own, entered with the registers of `m` and the memory `m2` of this state; it is given the two blocks and writes the result. -/
structure At27 [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m : MachineData) (k : Nat) (σ2 : RtState) (lines2 : Nat → BitVec 64 × Nat)
    (m2 : MachineData) (x : Fx) (v : Vw) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  home : Home rt (S - 288) σ T pool wp (sc.tbs 0) cell sc [] (rspOf m - BitVec.ofNat 64 S) m
  kept : CallKept rt (S - 288) σ T pool wp (sc.tbs 0) cell sc 656 [] (rspOf m - BitVec.ofNat 64 S) m σ2 lines2 [(v.rb, 8 * v.rc), (v.pb, 8 * v.pc)] m2
  args : v.a = a ∧ v.r = reg m .rdi
  eq : x = ⟨rt, σ2, { m2 with regs := m.regs }, S - 288, 656, x.Rd, InRange (reg m .rdi) 48, [(v.pb, 8 * v.pc), (v.rb, 8 * v.rc)]⟩
  ok : Ok' x v
  tr : Tr x v
  tabs : Tabs x
  cut : HAt x k c27 (blks [v.pos, v.rows]) (F27 v) g st

end

/-! ## The rows as scalars -/

theorem extRow_word : ∀ (n : Nat) (xs : List K), xs.length = 3 * n → ∀ i < 3 * n, (ProverAsm.Statement.limbWords ((extRow xs).getD (i / 3) 0)).getD (i % 3) 0 = (xs.getD i 0).lane.toNat
  | 0, _, _, i, hi => by omega
  | n + 1, [], h, _, _ => by simp at h
  | n + 1, [_], h, _, _ => by simp at h; omega
  | n + 1, [_, _], h, _, _ => by simp at h; omega
  | n + 1, c0 :: c1 :: c2 :: xs, h, i, hi => by
    show (ProverAsm.Statement.limbWords ((E.ofLimbs c0 c1 c2 :: extRow xs).getD (i / 3) 0)).getD (i % 3) 0 = _
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j + 3 =>
      rw [show (j + 3) / 3 = j / 3 + 1 by omega, show (j + 3) % 3 = j % 3 by omega, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact extRow_word n xs (by simp only [List.length_cons] at h; omega) j (by omega)

theorem extRow_len : ∀ (n : Nat) (xs : List K), xs.length = 3 * n → (extRow xs).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, [_], h => by simp at h; omega
  | n + 1, [_, _], h => by simp at h; omega
  | n + 1, a :: b :: c :: xs, h => by
    show (extRow xs).length + 1 = n + 1
    rw [extRow_len n xs (by simp only [List.length_cons] at h; omega)]

/-- The parts of a call of the walk's. -/
theorem fx_parts {x : Fx} {rt : Runtime} {σ : RtState} {m : MachineData} {S F : Nat} {Rd Wr : BitVec 64 → Prop} {gv : List (BitVec 64 × Nat)} (h : x = ⟨rt, σ, m, S, F, Rd, Wr, gv⟩) :
    x.rt = rt ∧ x.σ0 = σ ∧ x.m0 = m ∧ x.S = S ∧ x.Wr = Wr ∧ x.gv = gv := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opened rows, in the order of the queries. -/
theorem rows_es {v : Vw} (hl : ∀ q ∈ v.a.qs, (v.a.word q).length = 48) {p : BitVec 64} {d : MachineData} (h : Has (48 * v.nq) v.outW p d) (hm : Mapped d.dmem p (24 * (16 * v.nq))) :
    (v.a.qs.flatMap fun q ↦ extRow (v.a.word q)).length = 16 * v.nq ∧ BytesAt d.dmem p ((v.a.qs.flatMap fun q ↦ extRow (v.a.word q)).flatMap E.toBytes) := by
  have h16 : ∀ q ∈ v.a.qs, (extRow (v.a.word q)).length = 16 := fun q hq ↦ extRow_len 16 _ (hl q hq)
  have hlen := ProverAsm.Whir.Rec.OpenFirst.flat_len h16
  refine ⟨hlen, ProverAsm.Whir.Rec.OpenFirst.es_of_has (fun j hj ↦ ?_) (by rw [hlen]; exact hm)⟩
  rw [hlen] at hj
  have hnq : v.nq = v.a.qs.length := rfl
  have hq : j / 48 < v.a.qs.length := by omega
  rw [h j (by omega)]
  unfold ProverAsm.Whir.Rec.OpenFirst.eWords Vw.outW Vw.q
  rw [show j / 3 = 16 * (j / 48) + j % 48 / 3 by omega, show j % 3 = j % 48 % 3 by omega, ProverAsm.Whir.Rec.OpenFirst.flat_get h16 hq (by omega), List.getD_eq_getElem _ _ hq]
  exact (extRow_word 16 _ (hl _ (List.getElem_mem hq)) (j % 48) (by omega)).symm

/-! ## The join -/

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m : MachineData} {k : Nat} {σ2 : RtState} {lines2 : Nat → BitVec 64 × Nat}
  {m2 : MachineData} {x : Fx} {v : Vw} {g : Nat → BitVec 64} {st st' : MachineState} {ob jp : BitVec 64} {jc : Nat}

/-- **The second part's return is the call's.** -/
theorem open_post (hO : OpenPre rt S σ T pool wp cell sc a m) (hS : 288 ≤ S) (h27 : At27 rt S σ T pool wp cell sc a m k σ2 lines2 m2 x v g st) (hal : ob.toNat % 8 = 0) (hL : Left x v ob jp jc st') :
    OpenPost rt S σ T pool wp cell sc a m st'.data := by
  obtain ⟨H, hk, ⟨rfl, hvr⟩, eq, ok, tr, -, -⟩ := h27
  obtain ⟨-, -, hreg, hHp, hso, hres, hlen, hjc, hby, hrows, hne⟩ := hL
  obtain ⟨⟨σ3, hh⟩, hdf⟩ := id hHp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fx_parts eq
  have hSt : ∀ q, x.St q → scratchRet m (S - 288) q ∨ InRange (reg m .rdi) 48 q := fun q hq ↦ by
    unfold Fx.St at hq
    rw [e3, e4, e5] at hq
    exact hq
  rw [e1, e2, e3, e6] at hh
  rw [e2, e3, e4, e5, e6] at hso
  rw [e3] at hreg
  clear eq
  obtain ⟨gv, hgv⟩ : ∃ gv, gv = [(v.pb, 8 * v.pc), (v.rb, 8 * v.rc)] := ⟨_, rfl⟩
  rw [← hgv] at hh hso
  have hgo : ∀ b ∈ gv, b ∈ [(v.rb, 8 * v.rc), (v.pb, 8 * v.pc)] := fun b hb ↦ by rw [hgv] at hb; simpa [or_comm] using hb
  -- The stack.
  have hst := hO.rt.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hsub : ∀ {n : Nat}, n ≤ S → (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := fun hn ↦ ChunkWalk.toNat_sub (by omega)
  have hscr : ∀ q, scratch m (S - 288) q → scratch m S q := fun q hq ↦ by
    unfold scratch at hq ⊢
    rw [inRange_iff (by rw [hsub (by omega)]; omega), hsub (by omega)] at hq
    rw [inRange_iff (by rw [hsub (Nat.le_refl _)]; omega), hsub (Nat.le_refl _)]
    omega
  have hps : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) 288 q → scratch m S q := fun q hq ↦ Nat.lt_of_lt_of_le hq hS
  have hdisp : ∀ q, DispatchMem (S - 288) σ pool wp T sc m q → DispatchMem S σ pool wp T sc m q := fun q h ↦ h.imp_left (hscr q)
  have noB : ∀ q, ¬ InRegions [] q := fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  have back : ∀ q, RtMem σ2 T lines2 m2.dmem q → RtMem σ T sc.lines m.dmem q := fun q h ↦ (hk.back h).resolve_right (noB q)
  have src : ∀ q, InRegions gv q → RtMem σ T sc.lines m.dmem q := fun q ⟨b, hb, hq⟩ ↦ (hk.own_src (hgo b hb) hq).resolve_right (noB q)
  have base : ∀ q, HeapBase σ2 { m2 with regs := m.regs } gv q → RtMem σ T sc.lines m.dmem q := fun q h ↦
    h.elim (fun h ↦ back q (.inl h)) fun h ↦ h.elim (fun h ↦ back q (.inr (.inl h))) (src q)
  have offS : ∀ q, RtMem σ T sc.lines m.dmem q → ¬ scratchRet m S q := fun q hr hq ↦ by
    by_cases hc : InRange (rspOf m - BitVec.ofNat 64 S) 288 q
    · exact (H.ps_rt hc).2 hr
    · refine (H.stk_rt ?_).2 hr
      unfold scratchRet at hq ⊢
      rw [inRange_iff (by rw [hsub (Nat.le_refl _)]; omega), hsub (Nat.le_refl _)] at hq hc
      rw [inRange_iff (by rw [hsub (by omega)]; omega), hsub (by omega)]
      omega
  -- The pool and its threads.
  have pool' : ∀ q, PoolByte σ T pool wp cell sc m q → ¬ InRange (reg m .rdi) 48 q := fun q hq hr ↦ by
    have hm0 : (reg m .rdi, 48) ∈ v.a.regions m := by
      unfold OpenArgs.regions
      rw [List.append_assoc]
      exact List.mem_append_left _ List.mem_cons_self
    have hmem : ∀ l, InRegions (v.a.regions m ++ l) q := fun l ↦ ⟨(reg m .rdi, 48), List.mem_append_left _ hm0, hr⟩
    have key : DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → False := fun hq ↦ by
      obtain ⟨r, hr, hin⟩ := hmem (ProverAsm.Statement.tableRegions Open.openTables)
      exact (hO.shared.2.2.2.1 q hq).2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
    rcases hq with hq | hq | ⟨i, hi, hq⟩
    · exact key (.inl hq)
    · exact key (.inr hq)
    · exact hO.scratches q (cell_region hi hq) (hmem _)
  have noPool : ∀ q, PoolByte σ T pool wp cell sc m q → ¬ InRegions gv q := fun q hq ho ↦ (H.poolByte hq).2.1 (src q ho)
  have free : ∀ q, PoolByte σ T pool wp cell sc m q → ¬ σ2.own q ∧ ¬ x.St q ∧ ¬ InRegions gv q := fun q hb ↦
    ⟨fun ho ↦ (H.poolByte hb).2.1 (back q (.inl ho)), fun hs ↦ (hSt q hs).elim (H.poolByte hb).1 (pool' q hb), noPool q hb⟩
  have hD2 : DispatchRt rt σ2 σ3 pool wp cell T { sc with lines := lines2 } gv lines2 m2 st'.data := by
    have hline : ∀ i < T, 0 < (lines2 i).2 → lineBlock (lines2 i) ∉ gv := fun i hi _ hm ↦ hk.offLines _ (hgo _ hm) (List.mem_map_of_mem (List.mem_range.mpr hi))
    refine hh.dispatchRt (sc := { sc with lines := lines2 }) hk.ready (fun q hq ↦ free q (hk.pool_back (.inl hq))) hline
      (fun i hi q hq ↦ noPool q ?_) (fun q hq ↦ noPool q (hk.pool_back (.inl (.inl (.inl hq))))) (fun i h0 hi ho ↦ ?_) fun q hq ↦ free q (hk.pool_back (.inr (.inl hq)))
    · rcases hq with hq | hq | ⟨h0, hq⟩
      · exact .inr (.inr ⟨i, hi, hq⟩)
      · exact .inr (.inl (.inl ⟨i, hi, .inr hq⟩))
      · exact .inr (.inl (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr hq⟩⟩))
    · have hq : InRange (σ2.thr i) threadBytes (σ2.thr i) := inRange_self (by decide)
      exact noPool (σ2.thr i) (hk.pool_back (.inr (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hq⟩)⟩))) ⟨_, ho, hq⟩
  -- The two parts are one call.
  obtain ⟨freed, hfr, hD, hK⟩ := hk.run
  obtain rfl : freed = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ absurd (hfr b hb) List.not_mem_nil
  have hD3 := hD.trans hD2 hK ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ H.ready fun _ hb ↦ absurd hb List.not_mem_nil
  have hD4 : DispatchRt rt σ σ3 pool wp cell T sc [] lines2 m st'.data := dispatchRt_freed hD3 fun c hc ↦ .inr (by
    rw [List.nil_append] at hc
    refine ⟨?_, fun p hp ↦ .inl (src p ⟨c, hc, hp⟩)⟩
    exact Classical.or_iff_not_imp_left.mpr fun hl ↦ (hk.old c (hgo c hc) (Classical.not_not.mp hl)).resolve_left List.not_mem_nil)
  have hla := hD4.1.2.1
  have fresh : ∀ b ∈ [(jp, jc), (ob, 384 * v.nq)], FreshD S σ σ3 T sc.lines m st'.data b.1 b.2 ∧ ∀ i < T, b ≠ lineBlock (lines2 i) := fun b hb ↦ by
    have hl := hh.mem_live hb
    have hl2 := hla.2.2 b hl
    have hbase := fun q hq ↦ base q (hh.base b hb q hq)
    have hq0 := inRange_self (a := b.1) hl2.2.2.2.2.1
    refine ⟨⟨⟨hl2.1, hl2.2.1, fun i hi ↦ ⟨.inr (.inr (hbase _ (inRange_lt hi))), hla.1 b hl i hi, offS _ (hbase _ (inRange_lt hi))⟩⟩, hl, ?_⟩, fun i hi he ↦ ?_⟩
    · refine Classical.or_iff_not_imp_left.mpr fun hn ↦ ?_
      have hb0 : b ∈ σ.live := Classical.not_not.mp hn
      have hbb := live_byte H.rt.2.2.1 hb0 hq0
      rcases hbase _ hq0 with hx | hx | ⟨i, hi, hx⟩
      · exact absurd hx hbb.2
      · exact absurd hx (not_none_of_some hbb.1)
      · have hp0 : 0 < (sc.lines i).2 := Nat.pos_of_mul_pos_left (show 0 < (lineBlock (sc.lines i)).2 from Nat.lt_of_le_of_lt (Nat.zero_le _) hx)
        exact ⟨i, hi, live_eq H.rt.2.2.1 hb0 ((H.ready.1.2.2.2.1 i hi).2.1 hp0) hq0 hx⟩
    · have hp0 : 0 < (lineBlock (lines2 i)).2 := he ▸ hl2.2.2.2.2.1
      have hl0 : b ∈ σ2.live := he ▸ (hk.ready.1.2.2.2.1 i hi).2.1 (Nat.pos_of_mul_pos_left hp0)
      have hg : b ∈ gv := Classical.byContradiction fun hg ↦ hh.fresh b hb ⟨hl0, hg⟩
      exact hk.offLines b (hgo b hg) (by rw [he]; exact List.mem_map_of_mem (List.mem_range.mpr hi))
  have hbo := fresh (ob, 384 * v.nq) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hbj := fresh (jp, jc) List.mem_cons_self
  have e24 : 24 * (16 * v.nq) = 384 * v.nq := by omega
  have hn38 := ok.nq38
  have hzo := hHp.size (c := (ob, 384 * v.nq)) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hzj := hHp.size (c := (jp, jc)) List.mem_cons_self
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := hres
  rw [hvr] at w0 w8 w16 w24 w32 w40
  have us : ∀ {b : BitVec 64} {n : Nat}, WordAt st'.data.dmem b 8 n → n < 2 ^ 64 → UsizeAt st'.data.dmem b n := fun h hn ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h hn
  have hsl : v.opening.length < 2 ^ 64 := by omega
  have hwj : NoWrap jp v.opening.length := by
    have h1 : jp.toNat + jc < 2 ^ 64 := hzj.2.2.2
    unfold NoWrap
    omega
  obtain ⟨hl, hes⟩ := rows_es (v := v) (fun q hq ↦ tr.len q (tr.rows q hq)) hrows (by rw [e24]; exact (hla.2.2 _ (hh.mem_live (List.mem_cons_of_mem _ (List.mem_singleton_self _)))).1)
  refine ⟨σ3, lines2, ob, 16 * v.nq, jp, jc, hD4, ⟨fun r hr ↦ hreg r hr, fun q hq hm ↦ ?_⟩, hdf, fun q hq ↦ ?_, ⟨⟨16 * v.nq, us w0 (by omega), us w8 ob.isLt, ?_, ?_, by omega, hzo.2.2.1, hal⟩, ?_, hes⟩, us w0 (by omega),
    by rw [e24]; exact hbo.1, ⟨us w24 (by omega), ?_, ?_, hlen, hjc, hzj.2.2.1, hwj, hby⟩, hbj.1, fun e ↦ hne (by rw [e24] at e; exact e.symm), fun i hi ↦ ⟨by rw [e24]; exact hbo.2 i hi, hbj.2 i hi⟩⟩
  · -- What stays data memory.
    refine hh.kept q (fun hx ↦ hq ?_) (hK q (fun hx ↦ hq (hx.resolve_right (noB q))) hm)
    exact hx.elim (fun hx ↦ back q (.inl hx)) (src q)
  · -- What changed.
    have hnr : ¬ RtMem σ T sc.lines m.dmem q := fun hx ↦ hq (.inl (hdisp q (rtMem_disp hx)))
    refine (hso q fun hx ↦ ?_).trans ?_
    · rcases hx with hx | hx | hx | hx | hx
      · exact hnr (back q (.inl hx))
      · exact hq (.inl (.inl (hscr q hx)))
      · exact hq (.inr hx)
      · exact hnr (back q (.inr (.inl hx)))
      · exact hnr (src q hx)
    · show m2.dmem.get? q = m.dmem.get? q
      by_cases he : q = sc.tbs 0 + addrOf inTaskDtpoffLabel
      · have e1 := hk.inTask.byte (i := 0) (by omega)
        have e2 := H.task0.byte (i := 0) (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e1 e2
        rw [he, e1, e2]
      · refine hk.mem q fun hx ↦ ?_
        rcases hx with hx | hx | ⟨r, hr, hx⟩
        · exact hq (.inl (hdisp q hx))
        · refine he (sub_eq_zero.mp (BitVec.eq_of_toNat_eq ?_))
          have hx : (q - (sc.tbs 0 + addrOf inTaskDtpoffLabel)).toNat < 1 := hx
          have : (q - (sc.tbs 0 + addrOf inTaskDtpoffLabel)).toNat = 0 := by omega
          rw [this]
          rfl
        · rw [List.mem_singleton.mp hr] at hx
          exact hq (.inl (.inl (hps q hx)))
  · rw [hl]; exact us w16 (by omega)
  · rw [hl]
  · rw [hl, e24]; exact (hla.2.2 _ (hh.mem_live (List.mem_cons_of_mem _ (List.mem_singleton_self _)))).2.1
  · show UsizeAt _ (reg m .rdi + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) _
    rw [shift_add]; exact us w32 jp.isLt
  · show UsizeAt _ (reg m .rdi + BitVec.ofNat 64 24 + BitVec.ofNat 64 16) _
    rw [shift_add]; exact us w40 hsl

/-- **From the return of `rows` to the call's**, or a refused allocation. -/
theorem open_rest (hp : Placed code k) {Sm Ss Sk Sr kj : Nat} (hl : Lib rt (S - 288) Sm Ss Sk) (hfree : FreeSpec rt Sr) (hmal : MallocSpec rt Sr) (hgr : GrowVecsSpec rt Sr) (hj : JoinSpec kj rt Sr)
    (hSr : Sr + 944 ≤ S) (hO : OpenPre rt S σ T pool wp cell sc a m) (h27 : At27 rt S σ T pool wp cell sc a m k σ2 lines2 m2 x v g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ OpenPost rt S σ T pool wp cell sc a m st'.data) ∨ Runtime.AllocAbort st') st := by
  obtain ⟨e1, -, e3, e4, -, -⟩ := fx_parts h27.eq
  refine (walk_done hp h27.ok h27.tr h27.tabs (by rw [e1, e4]; exact hl) h27.cut).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨ob, gp, gc, lp, qb, tp, ts, g1, ha, h1⟩ | h1
  · refine (tail hp h27.ok h27.tr (by rw [e1]; exact hmal) (by rw [e1]; exact hfree) (by rw [e1]; exact hgr) (by rw [e1]; exact hj) (by rw [e4]; omega) h1).mono fun st2 h2 ↦ h2.imp_left fun ⟨jp, jc, h2⟩ ↦ ?_
    exact ⟨h2.1.trans (by rw [e3]; exact h27.kept.ret), h2.2.1.trans (by rw [e3]; rfl), open_post hO (by omega) h27 ha h2⟩
  · exact .done _ (.inr h1)

end

end

#guard_axioms open_post
#guard_axioms open_rest

end ProverX64V3Clmul.Whir.LigeroOpen
