module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.Calls
import all ProverX64V3Clmul.Whir.FoldMsg.Task.State
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Walks
import ProverAsm.Witness.X64.Lanes.Tpl

/-!
# `fold_and_msg_lsb`'s chunk closure: its loops over lines (x86-64)

A loop moves the whole lines of `64` bytes of a stage from the frame to a chunk, each with two non-temporal stores. `line1`: one line; `lines`: **the loop**; `move`: the next cut, as only
the chunk and two registers changed; `sI`: from the cut at the loop to the one after it.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (F192sAt f192Byte in_of noH num_eq nv_lit nv_lt nv_add)
open ProverX64V3Clmul.Ntt.Transpose (firstOf firstOf_le firstOf_align firstOf_lt)

set_option Elab.async false

public section

variable [Host] {A : TaskAt} {F G : ℕ → F192} {r : F192} {S : Nat} {m : MachineData} {s k : Nat} {h : Bool} {tr : MachineState → (MachineState → Prop) → Prop}

/-- A word without registers and memory. -/
@[expose] def pureS : Sym → Bool
  | .var _ | .lit _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => pureS a && pureS b
  | _ => false

/-- It has one value in two environments with the same regions and ghosts. -/
theorem pure_eval {e1 e2 : Env} (hr : e1.regions = e2.regions) (hv : e1.vars = e2.vars) : ∀ {t : Sym}, pureS t = true → t.eval e1 = t.eval e2
  | .var j, _ => congrFun hv j
  | .lit _, _ => rfl
  | .ptr q o, _ => by show e1.base q + _ = e2.base q + _; unfold Env.base; rw [hr]
  | .label _, _ => rfl
  | .bin o w a b, h => by
    have h := Bool.and_eq_true _ _ ▸ h
    show BinOp.apply o w (a.eval e1) (b.eval e1) = BinOp.apply o w (a.eval e2) (b.eval e2)
    rw [pure_eval hr hv h.1, pure_eval hr hv h.2]

/-- The check of a cut that follows with the same regions and words, and registers that did not change. -/
@[expose] def moveC (B C : Cut2) (ex : List Reg64) : Bool :=
  decide (C.rs = B.rs) && decide (C.ro = B.ro) && (C.labels.all fun p ↦ decide (B.labels.lookup p.1 = some p.2)) && decide (C.dirty = B.dirty) && C.born.isEmpty && B.born.isEmpty && C.bounds.isEmpty && C.vregs.isEmpty &&
    (C.words.all fun w ↦ decide (w ∈ B.words) && pureS w.v && decide (w.off + w.n ≤ sizeAt B.toCut w.r)) && C.regs.all fun p ↦ decide (B.S.reg p.1 = some p.2) && !ex.contains p.1 && pureS p.2

/-- **The next cut**, when only the registers `ex` and memory outside the cut's regions changed. -/
theorem move {B C : Cut2} {ex : List Reg64} (h : moveC B C ex = true) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st2 : MachineState}
    {Out : BitVec 64 → Prop} (hA : At2 k m 12752 Out noH B P g st) (hpc : st2.pc = Host.addrOf (k + C.i)) (hr : ∀ q, ex.contains q = false → st2.data.regs.get64 q = st.data.regs.get64 q)
    (hs : SameOutside st.data.dmem st2.data.dmem Out) (hk : Kept st.data.dmem st2.data.dmem)
    (hal : ∀ q ∈ C.aliases, q.1.eval (C.envAt k g st2.data) = (C.envAt k g st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) (hP : P' g st2.data) : At2 k m 12752 Out noH C P' g st2 := by
  unfold moveC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h5'⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hrg : C.toCut.regions g = B.toCut.regions g := by unfold Cut.regions; rw [h1]
  have er : (C.envAt k g st2.data).regions = (B.envAt k g st.data).regions := hrg
  have eb : ∀ q, (C.envAt k g st2.data).base q = (B.envAt k g st.data).base q := fun q ↦ by unfold Env.base; rw [er]
  have ev : ∀ {t : Sym}, pureS t = true → t.eval (C.envAt k g st2.data) = t.eval (B.envAt k g st.data) := pure_eval er rfl
  have out : ∀ q b n, (B.regions g)[q]? = some (b, n) → ∀ i < n, st2.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) := fun q b n hb i hi ↦
    hs _ (hA.outer q b n hb (by rw [h5']; exact List.not_mem_nil) i hi)
  have wf := hA.wf
  refine ⟨hpc, hA.fixed, ⟨fun q b n hb ↦ wf.noWrap q b n (er ▸ hb), fun q b n hb i hi ↦ hk _ (wf.mapped q b n (er ▸ hb) i hi), fun q q' b b' n n' hro hne hb hb' ↦
    wf.disjointOf q q' b b' n n' (by rw [show (B.envAt k g st.data).roRegions = B.ro from rfl, ← h2]; exact hro) hne (er ▸ hb) (er ▸ hb')⟩, ?_, hA.kept.trans hk, ?_, ?_, ?_, hP⟩
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) hal (fun p hp ↦ by rw [h7] at hp; cases hp) fun p hp ↦ by rw [h6] at hp; cases hp
    · obtain ⟨⟨a1, a2⟩, a3⟩ := h9 p hp
      rw [hr _ a2]
      exact (hA.m.regs _ _ a1).trans (ev a3).symm
    · obtain ⟨⟨a1, a2⟩, a3⟩ := h8 w hw
      have := hA.m.known w a1 i hi
      have e : (C.envAt k g st2.data).base w.r = (B.envAt k g st.data).base w.r := eb _
      rw [show (C.env g st2.data (Host.addrOf (k + C.ret)).toBitVec) = C.envAt k g st2.data from rfl, e, ev a2]
      refine Eq.trans ?_ this
      obtain ⟨b, n, hb, hn⟩ := regions_of_sizeAt (g := g) a3 (by omega)
      rw [Env.base_eq (env := B.envAt k g st.data) hb]
      exact out _ b n hb _ (by omega)
    · exact (eb p.2).trans (hA.m.labels p.1 p.2 (h3 p hp))
  · refine (hA.frame.trans hs).mono fun q hq ↦ ?_
    have hd : ∀ q, InLim (B.envAt k g st.data) B.dirty q → InLim (C.envAt k g st2.data) C.dirty q := fun q ⟨p, hp, b, n, hb, h⟩ ↦ ⟨p, h4 ▸ hp, b, n, er.symm ▸ hb, h⟩
    rcases hq with (hq | hq | hq | hq) | hq
    · exact .inl (hd q hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inr (.inr (.inl hq))
  · exact fun q b n hb hn i hi ↦ hA.outer q b n (hrg ▸ hb) (by rw [h5']; exact List.not_mem_nil) i hi
  · exact fun q hq ↦ by rw [h5] at hq; cases hq

/-! ## A line -/

/-- **After `q` lines** from the memory `d0`, the registers `rv` at the loop's start. -/
structure Lns (A : TaskAt) (F G : ℕ → F192) (r : F192) (h : Bool) (s : Nat) (rv : Reg64 → BitVec 64) (d0 : DataMem) (q : Nat) (d : MachineData) : Prop where
  regs : ∀ u, [Reg64.rsi, .rdi].contains u = false → d.regs.get64 u = rv u
  rsi : reg d .rsi = BitVec.ofNat 64 (64 * q)
  df : d.df = false
  same : SameOutside d0 d.dmem fun a ↦ ∃ i, fst A h s ≤ i ∧ i < fst A h s + 64 * q ∧ a = D A h s + BitVec.ofNat 64 i
  kept : Kept d0 d.dmem
  new : ∀ i, fst A h s ≤ i → i < fst A h s + 64 * q → d.dmem.get? (D A h s + BitVec.ofNat 64 i) = some (f192Byte (FD A F G r h (256 * s + i / 24)) (i % 24))

/-- The registers of the loop. -/
structure Rv (A : TaskAt) (m : MachineData) (h : Bool) (s : Nat) (rv : Reg64 → BitVec 64) : Prop where
  dst : rv (dstR h) = D A h s + BitVec.ofNat 64 (fst A h s)
  rcx : rv .rcx = gA A m 17 + BitVec.ofNat 64 (bufO h + 32 + fst A h s)
  rdx : rv .rdx = D A h s + BitVec.ofNat 64 (32 + fst A h s)
  rax : rv .rax = BitVec.ofNat 64 (lns A h s)

/-- The lines of a stage. -/
theorem lns_nums (hp : TaskPre A F G r S m) (hs : s < tot A) (h : Bool) : fst A h s ≤ 24 * cnt A s ∧ fst A h s < 64 ∧ fst A h s + lns A h s ≤ 24 * cnt A s ∧ lns A h s % 64 = 0 ∧
    (0 < lns A h s → ((D A h s).toNat + fst A h s) % 64 = 0) ∧ 24 * cnt A s - fst A h s = lns A h s + (24 * cnt A s - fst A h s) % 64 ∧ fst A h s % 8 = 0 := by
  have h1 := firstOf_le (D A h s).toNat (24 * cnt A s)
  have h2 := firstOf_lt (D A h s).toNat (24 * cnt A s)
  have h3 := firstOf_align (D := (D A h s).toNat) (B := 24 * cnt A s)
  have h4 := ProverX64V3Clmul.Ntt.Transpose.firstOf_mod (D A h s).toNat (24 * cnt A s) (Ds hp hs h).2.1 (by omega)
  unfold lns fst at *
  refine ⟨h1, h2, by omega, by omega, fun hp ↦ h3 (by omega), by omega, h4⟩

/-- The environment of a line. -/
@[expose] def envL (A : TaskAt) (m : MachineData) (h : Bool) (s q : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d [(D A h s + BitVec.ofNat 64 (fst A h s + 64 * q), 64), (gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q)), 64)] with roRegions := [1] }

theorem line1 (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr)
    {rv : Reg64 → BitVec 64} (hv : Rv A m h s rv) {d0 : DataMem} (hb : Bufs A F G r m s d0) (hk0 : Kept m.dmem d0) {q : Nat} (hq : 64 * q + 64 ≤ lns A h s) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + lineI h)) (hL : Lns A F G r h s rv d0 q st.data) : Eventually tr (fun st' ↦ Lns A F G r h s rv d0 (q + 1) st'.data ∧
      (64 * (q + 1) < lns A h s → st'.pc = Host.addrOf (k + lineI h)) ∧ (64 * (q + 1) = lns A h s → st'.pc = Host.addrOf (k + lineO h))) st := by
  have hg := good hp hS
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  obtain ⟨c1, c2, c3, -⟩ := cnt_le hs
  obtain ⟨d1, d2, d3, d4, d5⟩ := Ds hp hs h
  obtain ⟨n1, n2, n3, n4, n5, -, -⟩ := lns_nums hp hs h
  have hbo : 416 ≤ bufO h ∧ bufO h + 6144 ≤ 12704 := by cases h <;> decide
  have inS : ∀ q, ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) → scratchRet m S q := fun q hq ↦ (hg.scrR q).2 hq
  have al := n5 (by omega)
  have hdst : ∀ i < 64, D A h s + BitVec.ofNat 64 (fst A h s + 64 * q) + BitVec.ofNat 64 i = D A h s + BitVec.ofNat 64 (fst A h s + 64 * q + i) := fun i _ ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsrc : ∀ i < 64, gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q)) + BitVec.ofNat 64 i = gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q + i)) := fun i _ ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have hsN : ∀ i < 64, (gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q)) + BitVec.ofNat 64 i).toNat = (gA A m 17).toNat + (bufO h + (fst A h s + 64 * q + i)) := fun i hi ↦ by
    rw [hsrc i hi]; exact p4 _ (by omega)
  have hsS : ∀ i < 64, scratchRet m S (gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q)) + BitVec.ofNat 64 i) := fun i hi ↦ inS _ (by rw [hsN i hi]; have : 13672 ≤ S := hS; omega)
  have hdO : ∀ i < 64, A.O (D A h s + BitVec.ofNat 64 (fst A h s + 64 * q) + BitVec.ofNat 64 i) := fun i hi ↦ by rw [hdst i hi]; exact d5 _ (by omega)
  have hkm : Kept m.dmem st.data.dmem := hk0.trans hL.kept
  have rg0 : (envL A m h s q st.data).regions = [(D A h s + BitVec.ofNat 64 (fst A h s + 64 * q), 64), (gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q)), 64)] := rfl
  have b0 : (envL A m h s q st.data).base 0 = D A h s + BitVec.ofNat 64 (fst A h s + 64 * q) := Env.base_eq (by rw [rg0]; rfl)
  have b1 : (envL A m h s q st.data).base 1 = gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q)) := Env.base_eq (by rw [rg0]; rfl)
  have hwf : (envL A m h s q st.data).WFRo := by
    have nw1 : (D A h s + BitVec.ofNat 64 (fst A h s + 64 * q)).toNat + 64 ≤ 2 ^ 64 := by rw [d4 _ (by omega)]; omega
    have nw2 : (gA A m 17 + BitVec.ofNat 64 (bufO h + (fst A h s + 64 * q))).toNat + 64 ≤ 2 ^ 64 := by rw [p4 _ (by omega)]; omega
    have ap := KeccakGkr.StepSums.apart_of (by decide : 0 < 64) (by decide : 0 < 64) fun i hi j hj e ↦ (hp.offR _ (hdO i hi)).2 (e ▸ hsS j hj)
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hkm _ (hp.mapped _ (hdO i hi)), nw1⟩, ⟨fun i hi ↦ hkm _ (LocalJob.mapped_at hp.stack.2.2 (hsS i hi)), nw2⟩, trivial⟩ fun u u' x x' n n' hr hne h1 h2 ↦ ?_
    have h3 : u < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have h3' : u' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : u = 0 := by
      rcases (show u = 0 ∨ u = 1 by omega) with e | e
      · exact e
      · exact absurd (e ▸ List.mem_cons_self) hr
    obtain rfl : u' = 1 := by omega
    cases h1
    cases h2
    exact ap
  have hrg : ∀ u : Reg64, (Sym.reg u).eval (envL A m h s q st.data) = st.data.regs.get64 u := fun _ ↦ rfl
  have a0 : ∀ {u : Reg64} {B : BitVec 64} {n : Nat}, [Reg64.rsi, .rdi].contains u = false → rv u = B + BitVec.ofNat 64 n →
      (Sym.bin .add .W64 (.reg u) (.reg .rsi)).eval (envL A m h s q st.data) = B + BitVec.ofNat 64 (n + 64 * q) := fun h1 h2 ↦ by
    have e1 := (hrg _).trans ((hL.regs _ h1).trans h2)
    have e2 := (hrg .rsi).trans hL.rsi
    refine (add_ev e1 e2).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have dR : [Reg64.rsi, .rdi].contains (dstR h) = false := by cases h <;> rfl
  have hm0 : Match (envL A m h s q st.data) (sLine h) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial trivial ⟨ProverAsm.Witness.X64.Lanes.align_bound (r := 0) (k := 5) (by decide) ?_, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
    · show ((envL A m h s q st.data).base 0).toNat % 32 = 0
      rw [b0, d4 _ (by omega)]; omega
    · show _ = (envL A m h s q st.data).base 0 + BitVec.ofInt 64 0
      rw [b0]; exact (a0 dR hv.dst).trans (BitVec.add_zero _).symm
    · show _ = (envL A m h s q st.data).base 0 + BitVec.ofNat 64 32
      rw [b0, hdst 32 (by decide)]; exact (a0 rfl hv.rdx).trans (by congr 2; omega)
    · show _ = (envL A m h s q st.data).base 1 + BitVec.ofNat 64 32
      rw [b1, hsrc 32 (by decide)]; exact (a0 rfl hv.rcx).trans (by congr 2; omega)
    · show _ = (envL A m h s q st.data).base 0 + BitVec.ofInt 64 0
      rw [b0]
      exact ((add_ev rfl rfl).trans ((BitVec.add_comm _ _).trans (add_ev rfl rfl).symm)).trans ((a0 dR hv.dst).trans (BitVec.add_zero _).symm)
  have hok := wI_ok h
  unfold lineOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hok
  have cond : moreS.eval (envL A m h s q st.data) = decide (64 * (q + 1) < lns A h s) := by
    have e1 := (hrg .rsi).trans hL.rsi
    have e2 := (hrg .rax).trans ((hL.regs .rax rfl).trans hv.rax)
    exact (nv_lt (nv_add (nv_lit 64) e1) e2 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
  have fin : ∀ st' : MachineState, Match (envL A m h s q st.data) (SI h) st'.data → Lns A F G r h s rv d0 (q + 1) st'.data := fun st' hm ↦ by
    have hs' : SameOutside st.data.dmem st'.data.dmem fun a ↦ ∃ i, fst A h s + 64 * q ≤ i ∧ i < fst A h s + 64 * (q + 1) ∧ a = D A h s + BitVec.ofNat 64 i :=
      (hm.sameOutside_within hwf k3).mono fun a ⟨p, hp', b, n, hb, h1, h2⟩ ↦ by
        rw [List.mem_singleton.mp hp'] at hb h1 h2
        have hb : (envL A m h s q st.data).regions[0]? = some (b, n) := hb
        rw [rg0] at hb
        cases hb
        have e := d4 (fst A h s + 64 * q) (by omega)
        rw [e] at h1 h2
        dsimp only at h1 h2
        refine ⟨a.toNat - (D A h s).toNat, by omega, by omega, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [d4 _ (by omega)]
        omega
    refine ⟨fun u hu ↦ ?_, ?_, hm.df.trans hL.df, fun a ha ↦ (hs' a fun ⟨i, h1, h2, h3⟩ ↦ ha ⟨i, by omega, h2, h3⟩).trans (hL.same a fun ⟨i, h1, h2, h3⟩ ↦ ha ⟨i, h1, by omega, h3⟩),
      hL.kept.trans (hm.kept_ro hwf), fun i h1 h2 ↦ ?_⟩
    · have : u ∈ [Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
        cases u <;> first | exact absurd hu (by decide) | simp
      exact (hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp k2 u this))).trans (hL.regs u hu)
    · refine (hm.regs _ _ (of_decide_eq_true k1)).trans ?_
      exact (nv_add (nv_lit 64) ((hrg .rsi).trans hL.rsi)).trans (num_eq (by omega))
    · by_cases hi : i < fst A h s + 64 * q
      · refine (hs' _ fun ⟨j, h3, h4, h5⟩ ↦ ?_).trans (hL.new i h1 hi)
        have := congrArg BitVec.toNat h5
        rw [d4 _ (by omega), d4 _ (by omega)] at this
        omega
      · have hj : i - (fst A h s + 64 * q) < 64 := by omega
        have h3 := hm.mem 0 _ 64 (by rw [rg0]; rfl) (i - (fst A h s + 64 * q)) hj
        unfold memByte at h3
        rw [of_decide_eq_true (List.all_eq_true.mp k4 _ (List.mem_range.mpr hj)), hdst _ hj, show fst A h s + 64 * q + (i - (fst A h s + 64 * q)) = i by omega] at h3
        refine h3.trans ?_
        show some (Sym.byteOf ((envL A m h s q st.data).load 1 (8 * ((i - (fst A h s + 64 * q)) / 8)) 8) ((i - (fst A h s + 64 * q)) % 8)) = _
        rw [byteOf_load (by omega) (by decide), Nat.div_add_mod]
        show some ((st.data.dmem.get? ((envL A m h s q st.data).base 1 + BitVec.ofNat 64 (i - (fst A h s + 64 * q)))).getD 0) = _
        have e3 := hb h (i / 24) (show i / 24 < cnt A s by omega) (i % 24) (Nat.mod_lt _ (by decide))
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at e3
        have e4 : st.data.dmem.get? (gA A m 17 + BitVec.ofNat 64 (bufO h + i)) = d0.get? (gA A m 17 + BitVec.ofNat 64 (bufO h + i)) := hL.same _ fun hw ↦ by
          obtain ⟨j, _, h5, h6⟩ := hw
          have hO := d5 j (by omega)
          rw [← h6] at hO
          have : 13672 ≤ S := hS
          exact p5 _ hO (by rw [p4 _ (by omega)]; omega)
        rw [b1, hsrc _ hj, show fst A h s + 64 * q + (i - (fst A h s + 64 * q)) = i by omega, e4, e3]
        rfl
  refine walk_thenR hl hc (rI h) hwf ⟨trivial, trivial, trivial⟩ (fun u b n hb i hi ↦ ?_) (fun u b n hb hr i hi ↦ ?_) hpc hm0 ⟨?_, ?_, trivial⟩
  · rw [rg0] at hb
    rcases u with _ | _ | u
    · cases hb; exact .inr (.inl (hdO i hi))
    · cases hb; exact .inr (.inr (hsS i hi))
    · simp at hb
  · rw [rg0] at hb
    rcases u with _ | _ | u
    · cases hb; exact .inl (hdO i hi)
    · exact absurd List.mem_cons_self hr
    · simp at hb
  · rintro st' ⟨hm, hcs, hpc'⟩
    have h1 : 64 * (q + 1) < lns A h s := of_decide_eq_true (cond.symm.trans hcs.1)
    exact .done _ ⟨fin st' hm, fun _ ↦ hpc', fun h ↦ by omega⟩
  · rintro st' ⟨hm, hcs, hpc'⟩
    have h1 : ¬ 64 * (q + 1) < lns A h s := of_decide_eq_false (cond.symm.trans hcs.1)
    exact .done _ ⟨fin st' hm, fun h ↦ absurd h h1, fun _ ↦ hpc'⟩

/-- **The loop.** -/
theorem lines (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr)
    {rv : Reg64 → BitVec 64} (hv : Rv A m h s rv) {d0 : DataMem} (hb : Bufs A F G r m s d0) (hk0 : Kept m.dmem d0) : ∀ (n q : Nat), 64 * (q + n + 1) = lns A h s → ∀ {st : MachineState},
      st.pc = Host.addrOf (k + lineI h) → Lns A F G r h s rv d0 q st.data →
        Eventually tr (fun st' ↦ Lns A F G r h s rv d0 (lns A h s / 64) st'.data ∧ st'.pc = Host.addrOf (k + lineO h)) st
  | 0, q, hn, _, hpc, hL => (line1 hc hp hS hs hl hv hb hk0 (by omega) hpc hL).monoR fun _ h ↦ ⟨by rw [show lns A _ s / 64 = q + 1 by omega]; exact h.1, h.2.2 (by omega)⟩
  | n + 1, q, hn, _, hpc, hL => (line1 hc hp hS hs hl hv hb hk0 (by omega) hpc hL).bindR fun _ h ↦ lines hc hp hS hs hl hv hb hk0 n (q + 1) (by omega) (h.2.1 (by omega)) h.1

/-- The jump past the second loop changes nothing. -/
theorem jmpI (hc : Placed FoldAndMsgLsbClosure0.code k) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 231)) :
    Eventually tr (fun st' ↦ st'.pc = Host.addrOf (k + 54) ∧ (∀ u, st'.data.regs.get64 u = st.data.regs.get64 u) ∧ (∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) ∧ st'.data.df = st.data.df) st := by
  have hwf : ({ Env.ofMachine st.data [] with roRegions := [] } : Env).WFRo := Env.wf_of_ro trivial fun u _ _ _ _ _ _ _ hr _ ↦ by simp [Env.ofMachine] at hr
  have hm0 : Match { Env.ofMachine st.data [] with roRegions := [] } (initRo [] []) st.data := match_ofMachine_ro trivial trivial trivial trivial trivial
  refine walk_thenR hl hc wI2 hwf ⟨trivial, trivial⟩ (fun u b n hb ↦ by simp [Env.ofMachine] at hb) (fun u b n hb ↦ by simp [Env.ofMachine] at hb) hpc hm0 ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc'⟩
  refine .done _ ⟨hpc', fun u ↦ hm.regs u (.reg u) ?_, fun a ↦ hm.outside a fun u b n hb ↦ by simp [Env.ofMachine] at hb, hm.df⟩
  exact of_decide_eq_true (List.all_eq_true.mp (show allRegs.all (fun u ↦ decide (wI2.S0.reg u = some (.reg u))) = true by decide +kernel) u (mem_allRegs u))

/-- **From the cut at the loop to the one after it.** -/
theorem sI (hc : Placed FoldAndMsgLsbClosure0.code k) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState}
    (hA : AtT k (cx A S m) (cI h) (PI A F G r S m h s) st) : Eventually tr (AtT k (cx A S m) (cJ h) (PJ A F G r S m h s)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hs := hP.cp.at'.lt
  obtain ⟨n1, n2, n3, n4, -⟩ := lns_nums hp hs h
  have hpos := hP.pos
  have rg : ∀ {u : Reg64} {j : Nat}, (cI h).S.reg u = some (.var j) → reg st.data u = g j := fun h ↦ hA.m.regs _ _ h
  have hv : Rv A m h s fun u ↦ reg st.data u :=
    ⟨(rg (by cases h <;> rfl)).trans hP.g102, (rg (by cases h <;> rfl)).trans hP.g103, (rg (by cases h <;> rfl)).trans hP.g104, (rg (by cases h <;> rfl)).trans hP.g105⟩
  have h0 : Lns A F G r h s (fun u ↦ reg st.data u) st.data.dmem 0 st.data :=
    ⟨fun _ _ ↦ rfl, hA.m.regs _ (.lit 0) (by cases h <;> rfl), hP.keep.1, .refl _ _, .refl _, fun i h1 h2 ↦ by omega⟩
  have fin : ∀ st' : MachineState, Lns A F G r h s (fun u ↦ reg st.data u) st.data.dmem (lns A h s / 64) st'.data → st'.pc = Host.addrOf (k + (cJ h).i) → AtT k (cx A S m) (cJ h) (PJ A F G r S m h s) st' := fun st' hL hpc ↦ by
    have hsm : SameOutside st.data.dmem st'.data.dmem (May A S m s (oo (24 * cnt A s) h (fst A h s)) 0) := hL.same.mono fun q ⟨i, h1, h2, h3⟩ ↦ .inr ⟨h, i, by rw [oo, ite_eq_left rfl]; exact h1, by omega, h3⟩
    refine ⟨g, move (B := cI h) (ex := [.rsi, .rdi]) (by cases h <;> decide +kernel) hA hpc hL.regs (hL.same.mono fun q ⟨i, h1, h2, h3⟩ ↦ ?_) hL.kept
      (al_arg (by cases h <;> rfl) (by cases h <;> rfl) hP.low) ⟨⟨⟨keep_step hp hS hs hP.keep hsm (by decide) hL.df, hP.low, ?_⟩, hP.cp⟩, hP.g105⟩⟩
    · rw [h3]; exact .inl ((Ds hp hs h).2.2.2.2 i (by omega))
    · refine hP.mem.step hp hS hs hsm (by decide) (fun _ ↦ oo_le (by omega) _ _) (fun h' i h1 h2 ↦ ?_) fun _ ↦ .inl ⟨rfl, by decide⟩
      by_cases e : h' = h
      · subst e
        rw [oo, ite_eq_left rfl] at h1 h2
        exact hL.new i h1 (by omega)
      · rw [oo, ite_eq_right e] at h1 h2
        omega
  have hpc : st.pc = Host.addrOf (k + lineI h) := by cases h <;> exact hA.pc
  refine (lines hc hp hS hs hl hv (hP.mem.bufs rfl) hA.kept (lns A h s / 64 - 1) 0 (by omega) hpc h0).bindR fun st' ⟨hL, hpc'⟩ ↦ ?_
  cases h
  · exact .done _ (fin st' hL hpc')
  · refine (jmpI hc hl hpc').monoR fun st2 ⟨a1, a2, a3, a4⟩ ↦ fin st2 ⟨fun u hu ↦ (a2 u).trans (hL.regs u hu), (a2 _).trans hL.rsi, a4.trans hL.df, fun q hq ↦ (a3 q).trans (hL.same q hq),
      fun q hq ↦ by rw [a3]; exact hL.kept q hq, fun i h1 h2 ↦ (a3 _).trans (hL.new i h1 h2)⟩ a1

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
