module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Entry
public import ProverAsm.Bus.X64.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: the worker's slot filled, and the tasks run (x86-64)

- `new_go`: in an empty slot (657), to the call of `calloc`. `fill_go`: from its return (700), the block given, to the filled slot (37). `fail_go`: the claim's stop if `calloc` failed.
- `body_go`: from a full slot (37) to the claim's return, with the sums and the rows of all its tasks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (AddSpecIn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

sym_walk wE37 := run code claimJt cuts 37 s37
sym_walk wE657 := run code claimJt cuts 657 s657
sym_walk wE700 := run code claimJt cuts 700 s700
sym_walk wE719 := run code claimJt cuts 719 frS
sym_walk wE815 := run code claimJt cuts 815 frS
sym_walk wE690 := run code claimJt cuts 690 frS

public section

section
variable [Host] {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64}

theorem TOk.scratchR (hx : TOk x P W T slots dst) : FixR x x.E.scratch 8 [(0, T.maps.toNat)] :=
  hx.toOk.fixR (by decide) hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ hx.wr_rd (.inr (.inl h))) (by simp) ⟨at0 hx.inv.2.2.1, trivial⟩

theorem TOk.flagR (hx : TOk x P W T slots dst) {p : Option (BitVec 64)} : Rg x p (.fix, T.maps, 1) :=
  rdR (by decide) hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun _ hi ↦ hx.wr_rd (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat hi (by decide)))))))

/-- `maps` is set. -/
theorem TOk.flag (hx : TOk x P W T slots dst) {p : Option (BitVec 64)} {l : List (Nat × BitVec 64)} {d : DataMem} (h : Mem x p l d) : d.get? T.maps = some 1 := by
  have b := hx.inv.2.2.2.1 0 (by decide)
  have m := LibcWitness.inRange_ofNat (a := T.maps) (i := 0) (n := 1) (by decide) (by decide)
  rw [BitVec.add_zero] at b m
  have hr := hx.wr_rd (.inr (.inr (.inr (.inr (.inl m)))))
  rw [h.fix _ (.inl (.inl hr)), hx.toOk.same _ (.inl hr)]
  exact b

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ}

/-- **From a full slot to the claim's return.** -/
theorem body_go (hx : TOk x P W T slots dst) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 37)) (h : ReadySt x a v st.data) :
    Eventually (x.tr bs) (RetSt x a ((List.range' x.c.start (x.c.stop - x.c.start)).foldl (taskSums x.M) v)) st := by
  have hF := hx.hF
  have h0 := hx.off24
  have hlt := hx.lt
  have g2 := hx.inp.group.2
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  have R2 := hx.toOk.slotR (p := some a)
  obtain ⟨a0, -⟩ := e1 _ _ h.body.mem
  obtain ⟨-, -, l3, -⟩ := h.body.slot.holds
  have sAt : ∀ o, slotAt x.L x.c.worker (x.L.rowsOff + o) = x.sl + BitVec.ofNat 64 (24 + o) := fun o ↦ by rw [h0]; rfl
  rw [sAt] at l3
  have l2 : WordAt st.data.dmem (x.sl + BitVec.ofNat 64 32) 8 a.toNat := by
    have e : a = BitVec.ofNat 64 (wordOf st.data.dmem (x.sl + BitVec.ofNat 64 32) 8) := by
      have := sAt 8
      rw [show 24 + 8 = 32 from rfl] at this
      rw [← this, ← h.body.slot.ptr]; rfl
    refine ⟨fun i hi ↦ by rw [add_off]; exact h.body.mem.map .slot _ (R2.2.2 _ (by show _ < 640; omega)), ?_⟩
    conv_rhs => rw [e]
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)).symm
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.fold, 80), (x.sl, 640)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ rfl
  let E := wenv st.data rs [1] 0
  have hm : Match E s37 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (ptr0 _).symm, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial trivial
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have vg : (Sym.load 2 40 8).eval E = BitVec.ofNat 64 (4800 * x.M.group) := ld (b := x.sl) rfl l3
  obtain ⟨n, hn⟩ : ∃ n, x.c.stop - x.c.start = n + 1 := ⟨x.c.stop - x.c.start - 1, by omega⟩
  rw [hn]
  refine W1.walk hx.toOk.lift hp wE37 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  obtain ⟨m1, m2⟩ := h.body.walk hx.toOk hb (Nat.le_of_lt hlt) (l' := (40, x.E.fold) :: lArg x) (rs := [(.fix, x.E.fold, 80), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ W1.wf h1
    (lim := [(0, 8, 24), (0, 104, 120)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h) (by rw [hF]; simp [lArg])
    (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
  have sav : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 1416 → wrote8 wE37.S0 0 o = true → wroteS wE37.S0 0 o = y → y.eval E = v →
      WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦
    stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at hw) (by rw [hy]; exact hv)
  have M1 : Mem x (some a) (lLoop x a x.c.start) s.data.dmem := by
    refine { m1.mem with words := fun w hw ↦ ?_ }
    simp only [lLoop, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m1.mem.words _ (by simp [lArg])
    · exact sav (o := 8) (y := .load 2 40 8) (by decide) (by decide +kernel) (by decide +kernel) vg
    · exact sav (o := 16) (y := .load 2 32 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 2) rfl l2)
    · exact m1.mem.words _ (by simp)
    · exact m1.mem.words _ (by simp [lArg])
    · exact sav (o := 104) (y := .ptr 2 48) (by decide) (by decide +kernel) (by decide +kernel) (sAt 24).symm
    · exact sav (o := 112) (y := .load 1 0 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 1) rfl a0)
  have S1 : TaskSt x a v x.c.start s.data := ⟨⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, (h1.regs .rbp (.reg .rbp) (by decide +kernel)).trans h.rbp,
    ⟨M1, m1.slot, m1.tab⟩⟩, (h1.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)⟩
  refine (tasks_go hx hadd hb hp n x.c.start v (by omega) (Nat.le_refl _) h3 S1).bindR fun s1 h1 ↦ (ret_go hx hp h1.1 h1.2).monoR fun s2 h2 ↦ ?_
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.body.same hx.toOk (Nat.le_refl _) h2.2.2.2.2⟩

/-- **An empty slot**: to the call of `calloc` for its buffer. The scratch is empty, as `maps` is set. -/
theorem new_go (hx : TOk x P W T slots dst) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 657)) (h : SlSt x st.data) :
    Eventually (x.tr []) (fun s ↦ s.pc = Kraken.label! "calloc" ∧ retOf s.data = Host.addrOf (k + 700) ∧ rspOf s.data = x.B ∧ (reg s.data .rdi).toNat = bufBytes x.M ∧
      (reg s.data .rsi).toNat = 1 ∧ NewSt x s.data) st := by
  have hF := hx.hF
  have g : x.M.group = 2 ∨ x.M.group = 4 := (hx.task (t := x.c.start) hx.lt).2.1
  obtain ⟨R1, e1⟩ := hx.toOk.runR none
  obtain ⟨R2, e2⟩ := hx.toOk.initR none
  obtain ⟨R3, e3⟩ := hx.scratchR none
  obtain ⟨R4, e4⟩ := hx.toOk.groupIR none
  have R5 := hx.flagR (p := none)
  have gm : "calloc" ∈ runtimeSyms := by decide
  have R6 := hx.toOk.gotR (p := none) gm (by decide)
  have R7 := hx.toOk.slotR (p := none)
  obtain ⟨a0, -⟩ := e1 _ _ h.mem
  obtain ⟨b0, b8, -⟩ := e2 _ _ h.mem
  obtain ⟨c0, -⟩ := e3 _ _ h.mem
  obtain ⟨d0, -⟩ := e4 _ _ h.mem
  have f0 := hx.flag h.mem
  have g0 := at0 (h.mem.got hx.toOk gm (by decide))
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.run, 24), (x.E.initS, 16), (x.E.scratch, 8), (x.E.groupI, 8), (T.maps, 1), (gotAddr "calloc", 8), (x.sl, 640)]
  have hr : AllOf (Rg x none) [(.loc, x.B, x.F), (.fix, x.E.run, 24), (.fix, x.E.initS, 16), (.fix, x.E.scratch, 8), (.fix, x.E.groupI, 8), (.fix, T.maps, 1), (.fix, gotAddr "calloc", 8),
    (.slot, x.sl, 640)] := ⟨hx.toOk.locR, R1, R2, R3, R4, R5, R6, R7, trivial⟩
  have W1 : Win (x.rd []) (x.wr []) st.data.dmem rs [1, 2, 3, 4, 5, 6] := h.mem.win hx.toOk bufNone hr rfl
  let E := wenv st.data rs [1, 2, 3, 4, 5, 6] (Host.addrOf (k + 700)).toBitVec
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have vG : E.load 4 0 8 = BitVec.ofNat 64 x.M.group := ld (env := E) (r := 4) (b := x.E.groupI) rfl d0
  have eG : ((Sym.load 4 0 8).eval E).toNat = x.M.group := loadN (r := 4) rfl d0
  have vF : E.load 5 0 1 = 1#64 := by
    have e : E.base 5 + BitVec.ofNat 64 (0 + 0) = T.maps := (BitVec.add_zero _).trans rfl
    simp only [Env.load, List.range_one, List.map_cons, List.map_nil]
    rw [e, show E.mem0 = st.data.dmem from rfl, f0]
    decide
  have hm : Match E s657 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rcx.trans (ptr0 _).symm, h.r14.trans (ptr0 _).symm, trivial⟩
    trivial trivial ⟨(pt (r := 1) rfl a0).trans (ptr0 _).symm, (pt (r := 2) rfl b0).trans (ptr0 _).symm, (pt (r := 2) rfl b8).trans (ptr0 _).symm, (pt (r := 3) rfl c0).trans (ptr0 _).symm,
      (ptr0 _).symm, trivial⟩
  refine W1.walk hx.toOk.lift hp wE657 (ret := (Host.addrOf (k + 700)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro)
    ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
  case refine_3 =>
    have F : Fresh x ((40, x.E.fold) :: lArg x) s.data := h.walk hx hr W1.wf h1 (lim := [(0, 0, 8), (0, 72, 80)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h)
      (by rw [hF]; simp [lArg]) (by rw [hF]; rfl) (by decide +kernel)
    have w : WordAt s.data.dmem (x.B + BitVec.ofNat 64 72) 8 (8#64).toNat := stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at (S := wE657.S2) (by decide +kernel))
      (by rw [show wroteS wE657.S2 0 72 = .lit 8 by decide +kernel]; rfl)
    have num : ∀ {y : Sym} {n : Nat}, (y.eval E).toNat = n → n < 2 ^ 64 → y.eval E = BitVec.ofNat 64 n := fun h hn ↦ BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
    refine ⟨h3.1.trans (by rw [pt (r := 6) rfl g0]; exact Int64.ofBitVec_toBitVec _), h3.2, (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _), ?_, ?_,
      { F with mem := F.mem.cons w }, (h1.regs .rbx (.bin .mul .W64 (.load 4 0 8) (.lit 4800)) (by decide +kernel)).trans (num (by rw [tn_mul, eG, tn_lit]; omega) (by omega)),
      h1.regs .r13 (.lit 0) (by decide +kernel), (h1.regs .r14 (.ptr 7 0) (by decide +kernel)).trans (ptr0 _)⟩
    · rw [show reg s.data .rdi = _ from h1.regs .rdi (.bin .mul .W64 (.load 4 0 8) (.lit 38400)) (by decide +kernel), tn_mul, eG, tn_lit]
      show _ = 38400 * x.M.group
      omega
    · rw [show reg s.data .rsi = _ from h1.regs .rsi (.lit 1) (by decide +kernel)]; rfl
  all_goals
    exfalso
    have cc := cc.1
    revert cc
  · show ¬ SBool.eval E _ = true
    simp only [SBool.eval, Sym.eval, vF]
    decide
  · show ¬ SBool.eval E _ = true
    simp only [SBool.eval, Sym.eval, vG]
    rcases g with g | g <;> rw [g] <;> decide
  · show ¬ SBool.eval E _ = false
    simp only [SBool.eval, Sym.eval, vG]
    rcases g with g | g <;> rw [g] <;> decide

/-- **`calloc` failed**: the claim stops at `handle_error`. -/
theorem fail_go (hx : TOk x P W T slots dst) (hp : Placed code k) (hst : ∀ s, ClaimNull (tableCalls k) s → x.stp s) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 700))
    (hrsp : rspOf st.data = x.B + 8#64) (h : NewSt x st.data) (hax : reg st.data .rax = 0) (why : Host.refuses) : Eventually (x.tr []) x.stp st := by
  have gm : "memset" ∈ runtimeSyms := by decide
  have R1 := hx.toOk.gotR (p := none) gm (by decide)
  have R2 := hx.toOk.slotR (p := none)
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (gotAddr "memset", 8), (x.sl, 640)]
  have W1 : Win (x.rd []) (x.wr []) st.data.dmem rs [1] :=
    h.mem.win hx.toOk bufNone (rs := [(.loc, x.B, x.F), (.fix, gotAddr "memset", 8), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ rfl
  let E := wenv st.data rs [1] (Host.addrOf (k + 719)).toBitVec
  have hm : Match E s700 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨hrsp, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨(ptr0 _).symm, trivial⟩
  have loc : ∀ {m : MachineData}, (∀ q, m.dmem.get? q = st.data.dmem.get? q) → Win (x.rd []) (x.wr []) m.dmem [(x.B, x.F)] [] := fun q ↦
    (h.mem.same q).win hx.toOk bufNone (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have run : Eventually (step1Acc (x.rd []) (x.wr []) Host.exe) VecExit st := by
    refine W1.walk (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp wE700 (ret := (Host.addrOf (k + 719)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro)
      ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
    · have q := quiet W1.wf h1 (by decide +kernel)
      refine (loc q).walk (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp wE815 (ret := 0) h3 (frM hx ((h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl)) (by ats) ⟨fun s1 ⟨f1, _, f3⟩ ↦ ?_, trivial⟩
      have q1 := quiet (loc q).wf f1 (by decide +kernel)
      refine (loc fun p ↦ (q1 p).trans (q p)).walk (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp wE690 (ret := (Host.addrOf (k + 693)).toBitVec) f3 (frM hx ((f1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl))
        (by repeat' first | exact trivial | exact rfl | apply And.intro) ⟨fun s' ⟨g1, _, g3⟩ ↦ .done _ ⟨g3.1, ?_⟩, trivial⟩
      rw [show reg s'.data .rdi = _ from g1.regs .rdi (.reg .rdi) (by decide +kernel)]
      refine ⟨?_, why⟩
      show reg s1.data .rdi ≠ 0
      rw [show reg s1.data .rdi = _ from f1.regs .rdi (.lit 8) (by decide +kernel)]
      show BitVec.ofNat 64 8 ≠ 0
      decide
    · exfalso
      have cc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = false := cc.1
      rw [cv_eq, tn_test, show (Sym.reg .rax).eval E = _ from hax, tn_lit, decide_eq_false_iff_not] at cc
      exact cc rfl
  refine ((ClaimNull.of_run (calls := tableCalls k) (s := .c "calloc" (Host.addrOf (k + 700)) VecExit) (List.mem_singleton_self _) hpc hax why run).of_lift
    fun s P h ↦ hx.toOk.lift s P h).monoR fun s hs ↦ hst s hs

/-- **The new buffer in the slot**, after the empty scratch, and the sums zero. -/
theorem fill_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 700)) (hrsp : rspOf st.data = x.B + 8#64)
    (h : NewSt x st.data) (hax : reg st.data .rax = a) (ha : a ≠ 0) (hmap : ∀ q, InRange a (bufBytes x.M) q → (st.data.dmem.get? q).isSome) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 37) ∧ ReadySt x a (fun _ _ ↦ 0) s.data) st := by
  have hF := hx.hF
  have h0 := hx.off24
  have hlt := hx.lt
  have hle := hx.le
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨-, -, -, -, -, -, n2, -⟩ := hx.toOk.task (t := x.c.start) hlt
  have sAt : ∀ o, slotAt x.L x.c.worker (x.L.rowsOff + o) = x.sl + BitVec.ofNat 64 (24 + o) := fun o ↦ by rw [h0]; rfl
  have gm : "memset" ∈ runtimeSyms := by decide
  have R1 := hx.toOk.gotR (p := some a) gm (by decide)
  have R2 := hx.toOk.slotR (p := some a)
  have M0 := Mem.withBuf h.mem hmap
  have g0 := at0 (M0.got hx.toOk gm (by decide))
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (gotAddr "memset", 8), (x.sl, 640)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1] :=
    M0.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, gotAddr "memset", 8), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ rfl
  let E := wenv st.data rs [1] (Host.addrOf (k + 719)).toBitVec
  have hm : Match E s700 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨hrsp, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨(ptr0 _).symm, trivial⟩
  refine W1.walk hx.toOk.lift hp wE700 (ret := (Host.addrOf (k + 719)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro)
    ⟨fun s ⟨_, cc, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  · exfalso
    have cc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := cc.1
    rw [cv_eq, tn_test, show (Sym.reg .rax).eval E = _ from hax, decide_eq_true_eq] at cc
    exact ha (BitVec.eq_of_toNat_eq cc)
  obtain ⟨m1, m2⟩ := M0.walk hx.toOk hb.opt (l' := (40, x.E.fold) :: lArg x) (rs := [(.fix, gotAddr "memset", 8), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ W1.wf h1
    (lim := [(0, 0, 8), (2, 0, 48)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ List.mem_cons_of_mem _ h) (by rw [hF]; simp [lArg])
  have sv : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 640 → wrote8 wE700.S1 2 o = true → wroteS wE700.S1 2 o = y → y.eval E = v →
      WordAt s.data.dmem (x.sl + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦ stored h1 (r := 2) (b := x.sl) (n := 640) rfl ho (wrote8_at hw) (by rw [hy]; exact hv)
  have w0 := sv (o := 0) (y := .reg .r13) (by decide) (by decide +kernel) (by decide +kernel) h.r13
  have w8 := sv (o := 8) (y := .load 0 72 8) (by decide) (by decide +kernel) (by decide +kernel) (M0.load (v := 8#64) (by simp))
  have w16 := sv (o := 16) (y := .reg .r13) (by decide) (by decide +kernel) (by decide +kernel) h.r13
  have w24 := sv (o := 24) (y := .reg .rbx) (by decide) (by decide +kernel) (by decide +kernel) h.rbx
  have w32 := sv (o := 32) (y := .reg .rax) (by decide) (by decide +kernel) (by decide +kernel) hax
  have w40 := sv (o := 40) (y := .reg .rbx) (by decide) (by decide +kernel) (by decide +kernel) h.rbx
  have e48 : (BitVec.ofNat 64 (4800 * x.M.group)).toNat = 4800 * x.M.group := by rw [BitVec.toNat_ofNat]; omega
  rw [e48] at w24 w40
  have hpc' : s.pc = Kraken.label! "memset" := h3.1.trans (by
    rw [show (Sym.load 1 0 8).eval E = _ from ldW (env := E) (r := 1) (b := gotAddr "memset") rfl g0]; exact Int64.ofBitVec_toBitVec _)
  refine (memset_go hx.toOk hb.opt hpc' ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.df.trans h.df) m1 (by rw [hF]; simp [lArg]) (κ := .slot) (.inl rfl)
    (R2.sub (o := 48) (m := 576) (by decide) (by decide)) (h1.regs .rdi (.ptr 2 48) (by decide +kernel)) (h1.regs .rsi (.lit 0) (by decide +kernel))
    (by rw [show reg s.data .rdx = _ from h1.regs .rdx (.lit 576) (by decide +kernel)]; rfl)).bindR fun s1 ⟨r, hz⟩ ↦ ?_
  have cs : ∀ g, calleeSaved g = true → reg s1.data g = reg s.data g := r.regs
  have sn : x.sl.toNat + 640 ≤ 2 ^ 64 := R2.2.1
  have hd : ∀ o, o + 8 ≤ 48 → ∀ i < 8, s1.data.dmem.get? (x.sl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = s.data.dmem.get? (x.sl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [add_off]
    refine r.rest _ (R2.2.2 _ (by show o + i < 640; omega)) fun hq ↦ ?_
    rw [Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hq
    omega
  have w0 := w0.of_agree (hd 0 (by decide))
  have w8 := w8.of_agree (hd 8 (by decide))
  have w16 := w16.of_agree (hd 16 (by decide))
  have w24 := w24.of_agree (hd 24 (by decide))
  have w32 := w32.of_agree (hd 32 (by decide))
  have w40 := w40.of_agree (hd 40 (by decide))
  have z : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := BitVec.add_zero
  have SL : SlotAt x a (fun _ _ ↦ 0) s1.data.dmem := by
    refine ⟨?_, ?_, fun j hj ↦ ?_, ?_, ?_, fun n hn ↦ ?_⟩
    · rw [z] at w0; rw [w0.2]; decide
    · show BitVec.ofNat 64 (wordOf _ (slotAt x.L x.c.worker (x.L.rowsOff + 8)) 8) = a
      rw [sAt, w32.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · unfold preWords at hj ⊢
      rw [ite_eq_right (by omega)] at hj ⊢
      have hj : j < 3 := hj
      interval_cases j
      · exact w0
      · exact w8
      · exact w16
    · rw [h0]; exact w24
    · rw [sAt]; exact w40
    · unfold sumsAddr
      rw [sAt]
      refine wordAt_of_digits (show 0 < 256 ^ 8 by decide) fun i hi ↦ ?_
      rw [add_off]
      refine (hz _ (by omega)).trans ?_
      rw [Nat.zero_div]; rfl
  have W2 : Win (x.rd bs) (x.wr bs) s1.data.dmem [(x.B, x.F)] [] := r.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have e32 : ((Sym.load 0 32 8).eval (wenv s1.data [(x.B, x.F)] [] 0)).toNat = x.c.start := r.mem.loadN (by simp [lArg]) (by omega)
  have e48 : ((Sym.load 0 48 8).eval (wenv s1.data [(x.B, x.F)] [] 0)).toNat = x.c.stop := r.mem.loadN (by simp [lArg]) (by omega)
  refine W2.walk hx.toOk.lift hp wE719 (ret := 0) (r.pc.trans h3.2) (frM hx r.rsp) (by ats) ⟨fun s2 ⟨g1, _, g3⟩ ↦ .done _ ⟨g3, ?_⟩, fun s2 ⟨_, cc, _⟩ ↦ ?_, trivial⟩
  · have q := quiet W2.wf g1 (by decide +kernel)
    have k2 := stays_at g1 (L := [.r14, .rbp]) (by decide +kernel)
    exact ⟨⟨(g1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, g1.df.trans r.df,
      (k2 _ (by simp)).trans ((cs _ rfl).trans ((h1.regs .rbp (.reg .rbp) (by decide +kernel)).trans h.rbp)),
      (show Body x a ((40, x.E.fold) :: lArg x) _ x.c.start s1.data.dmem from ⟨r.mem, SL, fun u h1 h2 ↦ absurd h1 (by omega)⟩).same hx.toOk (Nat.le_of_lt hlt) q⟩,
      (g1.regs .rbx (.load 0 40 8) (by decide +kernel)).trans (r.mem.load (by simp)),
      (k2 _ (by simp)).trans ((cs _ rfl).trans ((h1.regs .r14 (.ptr 2 0) (by decide +kernel)).trans (ptr0 _)))⟩
  · exfalso
    ev [e32, e48] at cc
    omega

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
