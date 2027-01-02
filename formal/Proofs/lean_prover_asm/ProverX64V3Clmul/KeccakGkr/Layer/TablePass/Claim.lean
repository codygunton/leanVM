module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Fill
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Spec
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: a claim of its job (x86-64)

`table_runs`: every claim runs from its entry to its return, or stops at a refused `calloc` of its worker's buffer. Its segments end at `__tls_get_addr` and at the `calloc`; a claim that
finds its slot full ends its second segment at no call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (AddSpecIn addFrame)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)

public section

section
variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ}

/-- **A full slot**: the second segment ends at once, and the third runs the tasks. -/
theorem full_run (hx : TOk x P W T slots dst) (hadd : AddSpecIn x.S') (hp : Placed code k) (hfull : wordOf x.m0.dmem x.sl 8 ≠ emptyWord)
    (hH : HeldOk x.S (RdNum True x.tb (PassRd x.E x.R x.WRd)) ((passSlot x.L x.M).Wr (RowsOut x.L x.M) x.c) x.m0 ((Ks x).H x.c.worker x.m0.dmem))
    {ks : List Claim} (hI : (Ks x).I x.c.worker ks x.m0.dmem) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 37)) (h : SlSt x st.data) :
    x.Go (MidC x) (EndC x) 1 [] st := by
  have holds : ∀ {ks : List Claim}, (Ks x).I x.c.worker ks x.m0.dmem → SlotHolds x.L x.M x.c.worker ((passSlot x.L x.M).val ks) x.m0.dmem := fun {ks} hI ↦ by
    have hI : (passSlot x.L x.M).After x.c.worker ks x.m0.dmem := hI
    unfold WSlot.After at hI
    by_cases hk : ks = []
    · rw [ite_eq_left hk] at hI; exact absurd hI hfull
    · rw [ite_eq_right hk] at hI; exact hI.2
  have e := held_full hfull
  obtain ⟨hb, hrd⟩ := buf_held hH (a := slotBuf x.m0.dmem x.L x.c.worker) (by rw [e]; exact List.mem_singleton_self _)
  have hl : ∀ w ∈ (40, x.E.fold) :: lArg x, w.1 + 8 ≤ x.F := by rw [hx.hF]; simp [lArg]
  refine AllocGo.pad (k := 0) 1 st fun d' hd ↦ ?_
  obtain ⟨M1, kin⟩ := h.mem.pause hx.toOk bufNone hl hd
  have sl : ∀ q, x.In none .slot q → d'.get? q = x.m0.dmem.get? q := fun q hq ↦ (kin .slot q hq).trans (h.slot q hq)
  refine ⟨mid_same hx.toOk sl, ?_⟩
  have M2 := Mem.withBuf M1 (a := slotBuf x.m0.dmem x.L x.c.worker) fun q hq ↦ by
    obtain ⟨r, m⟩ := hrd q hq
    rw [hd q r]; exact h.kept q r m
  have S0 : SlotAt x (slotBuf x.m0.dmem x.L x.c.worker) ((passSlot x.L x.M).val ks) x.m0.dmem := ⟨hfull, rfl, holds hI⟩
  refine go_end ((body_go hx hadd hb hp (v := (passSlot x.L x.M).val ks) (st := ⟨{ st.data with dmem := d' }, st.pc⟩) hpc ⟨⟨h.rsp, h.df, h.rbp, ⟨M2, S0.agree (p := none) hx.toOk sl, fun u h1 h2 ↦ absurd h1 (by omega)⟩⟩, h.rbx, h.r14⟩).monoR
    fun s hs ↦ .inr (end_of (.inl (by rw [e]; exact List.mem_singleton_self _)) (fun b hb ↦ by rw [e] at hb; exact List.mem_singleton.1 hb) (fun ks' hks' i j hj ↦ ?_) hs))
  have a1 := (holds hks').2.2.2 (9 * i.val + j) (by have := i.isLt; omega)
  have a2 := (holds hI).2.2.2 (9 * i.val + j) (by have := i.isLt; omega)
  have ei : (⟨(9 * i.val + j) / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext (by have := i.isLt; show (9 * i.val + j) / 9 % 8 = i.val; omega)
  rw [ei, show (9 * i.val + j) % 9 = j by omega] at a1 a2
  exact a1.2.symm.trans a2.2

/-- **An empty slot**: the second segment ends at the `calloc` of the buffer, and the third fills the slot and runs the tasks, or stops. -/
theorem empty_run (hx : TOk x P W T slots dst) (hadd : AddSpecIn x.S') (hp : Placed code k) (hst : ∀ s, ClaimNull (tableCalls k) s → x.stp s)
    (hemp : wordOf x.m0.dmem x.sl 8 = emptyWord) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 657)) (h : SlSt x st.data) : x.Go (MidC x) (EndC x) 1 [] st := by
  have g := hx.inp.group
  have e := held_empty hemp
  refine go_call ((new_go hx hp hpc h).monoR fun s ⟨p1, p2, p3, p4, p5, h1⟩ ↦ .inr (.calloc (hx.toOk.heapCall p3 h1.df h1.mem.low) p1
    (by rw [p4, p5]; have := (bufBytes_pos hx.toOk).1; omega) fun st' bs' ⟨hc, hr⟩ ↦ ?_))
  have hl : ∀ w ∈ (72, 8#64) :: (40, x.E.fold) :: lArg x, w.1 + 8 ≤ x.F := by rw [hx.hF]; simp [lArg]
  have F1 := h1.toFresh.back hx p3 hl hc
  have cs : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := hc.regs
  have N1 : NewSt x st'.data := ⟨F1, (cs _ rfl).trans h1.rbx, (cs _ rfl).trans h1.r13, (cs _ rfl).trans h1.r14⟩
  have rsp : rspOf st'.data = x.B + 8#64 := by rw [hc.rsp, p3]
  have pc' := hc.pc.trans p2
  refine ⟨mid_same hx.toOk F1.slot, ?_⟩
  rcases hr with ⟨r0, rfl, why⟩ | ⟨nb, -, -, rfl⟩
  · exact go_end ((fail_go hx hp hst pc' rsp N1 r0 why).monoR fun _ h ↦ .inl h)
  rw [p4, p5, Nat.mul_one] at nb ⊢
  have hb : Buf x [(reg st'.data .rax, bufBytes x.M)] (reg st'.data .rax) := by
    refine ⟨nb.noWrap, fun q hq ↦ .inr (.inr ⟨_, List.mem_singleton_self _, hq⟩), fun q hq ↦ ?_⟩
    have h := nb.off q hq
    exact ⟨fun h' ↦ h (h'.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))), fun h' ↦ h (.inr (.inr (.inl h'))), fun h' ↦ h (.inr (.inl (.inl (.inl h')))),
      fun h' ↦ h (.inr (.inl (.inl (.inr h'))))⟩
  refine go_end ((fill_go hx hb hp pc' rsp N1 rfl nb.ne fun q hq ↦ ?_).bindR fun s1 h2 ↦ (body_go hx hadd hb hp h2.1 h2.2).monoR fun s2 h3 ↦ .inr ?_)
  · obtain ⟨g1, g2⟩ := (Sym.inRange_iff nb.noWrap).1 hq
    obtain ⟨i, hi, rfl⟩ := addr_of_range g1 g2
    exact nb.mapped i hi
  · refine end_of (.inr (List.mem_singleton_self _)) (fun b hb ↦ by rw [e] at hb; exact absurd hb List.not_mem_nil) (fun ks hks i j _ ↦ ?_) h3
    have hI : (passSlot x.L x.M).After x.c.worker ks x.m0.dmem := hks
    unfold WSlot.After at hI
    by_cases hk : ks = []
    · subst hk; rfl
    · rw [ite_eq_right hk] at hI; exact absurd hemp hI.1

/-- **A claim's whole walk.** -/
theorem claim_run (hx : TOk x P W T slots dst) (hadd : AddSpecIn x.S') (hp : Placed code k) (hst : ∀ s, ClaimNull (tableCalls k) s → x.stp s)
    (hH : HeldOk x.S (RdNum True x.tb (PassRd x.E x.R x.WRd)) ((passSlot x.L x.M).Wr (RowsOut x.L x.M) x.c) x.m0 ((Ks x).H x.c.worker x.m0.dmem))
    {ks : List Claim} (hI : (Ks x).I x.c.worker ks x.m0.dmem) : x.Go (MidC x) (EndC x) 2 [] ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  refine go_call ((enter_go hx hp).monoR fun s ⟨p1, p2, p3, p4, h1⟩ ↦ .inr (.tls (hx.toOk.heapCall p3 h1.df h1.mem.low) p1
    (fun q hq ↦ by rw [p4] at hq; exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))))))))))
    (by rw [p4]; exact hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) fun st' hc hax ↦ ?_))
  have F1 := h1.toFresh.back hx p3 (by rw [hx.hF]; simp [lArg]) hc
  have cs : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := hc.regs
  have E1 : EntSt x st'.data := ⟨F1, (cs _ rfl).trans h1.rbx, (cs _ rfl).trans h1.r14⟩
  have tl : wordOf s.data.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 = 0 := by
    have rd : ∀ i < 8, PassRd x.E x.R x.WRd (addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_off]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat (by omega) (by decide)))))))))))))))))
    exact (h1.mem.rd hx.toOk hx.inp.tls.2 rd).2
  rw [p4, tl] at hax
  refine ⟨mid_same hx.toOk F1.slot, go_run ((slot_go hx hp (hc.pc.trans p2) (by rw [hc.rsp, p3]) (hax.trans (BitVec.add_zero _)) E1).monoR fun s1 ⟨h2, h3⟩ ↦ .inr ?_)⟩
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact empty_run hx hadd hp hst h4 h3 h2
  · exact full_run hx hadd hp h4 hH hI h3 h2

end

/-- **The claims of `Layer::table`'s job.** -/
theorem table_runs : TableRuns := by
  intro _ k kA S S' rt tbs cell vt stop e hp hpA hst E T slots dst W P R h c hc m ks hpre hgot hnum hmap _ hsame hI hH
  obtain ⟨r1, r2, r3, r4, r5, r6, -, -, -, r7⟩ := hpre
  have room : 1488 + 4816 + S' ≤ S := h.room
  have inp := h.mem
  have ok := inp.ok (.inr rfl)
  have h1 := r4.1
  have hV : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  have hA := and32 (rspOf m - BitVec.ofNat 64 48)
  rw [hV] at hA
  have hB : ((rspOf m - BitVec.ofNat 64 48 &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1416).toNat =
      (rspOf m).toNat - 48 - ((rspOf m).toNat - 48) % 32 - 1416 := by
    rw [BitVec.toNat_sub, hA, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  generalize hy : (rspOf m - BitVec.ofNat 64 48 &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1416 = B at hB
  let x : Cx := ⟨E, tableLay slots dst, W.pass P, R, TableRd E T W, rt, S, S', m, tbs c.worker, c, e, B, 1416, stop⟩
  have hx : TOk x P W T slots dst := {
    lt := hc.1, le := hc.2.1, w := hc.2.2, rdi := r1, rsi := r2, rdx := r3, stack := r4, align := r5, df := r7, budget := h.budget
    bAl := by show B.toNat % 16 = 8; omega
    bHi := by show B.toNat + 1416 + 48 ≤ (rspOf m).toNat; omega
    bLo := by show (rspOf m).toNat - S + (4816 + S') ≤ B.toNat; omega
    f8 := by show 8 ≤ 1416; decide
    inp := inp, rows := .inr rfl
    same := fun q hq ↦ hsame q (by
      rcases hq with hq | hq
      · exact ⟨.inl hq, fun hl ↦ (inp.slotsApart q (inp.line_slots hc.2.2 hl)).1 hq⟩
      · exact ⟨.inr (.inr hq), (ok.out c q hc hq).2 _ hc.2.2⟩)
    off := r6, map := hmap, num := hnum trivial, got := hgot
    hL := rfl, hM := rfl, hR := rfl, hF := rfl, hB := hy.symm, al := by show B.toNat % 32 = 24; omega
    rounds := h.rounds, even := h.even, blocks := h.blocks }
  exact claim_run hx (RoundAdd.add_specIn hpA) hp hst hH hI

#guard_axioms table_runs

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
