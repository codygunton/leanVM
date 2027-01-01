module

public import ProverAsm.Witness.X64.FromCommitted.Head.StepsLoop
public meta import ProverAsm.Witness.X64.FromCommitted.Head.Walks
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule

/-!
# `from_committed` up to the tasks

`head_run`: from the entry the function reaches the pool's dispatch (`h213`, two blocks and two threads or more) or the
call of the trampoline by the caller itself (`h323`), with the extent and the slots allocated, the slots filled, the
job's environment on the frame and `IN_TASK` set (`PEnd`); or a failed allocation ends in a stop entry.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Witness.X64.FromCommitted.Tail (jt LF Area Clean RtNow Rc ult_eval eq_eval outLow not_unm)
open ProverAsm.Witness.X64.BlockLanes.Into (malloc_mem)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {y : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- After `__tls_get_addr`. -/
def P198 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := P181 y g d ∧ g 41 = y.tb

/-- **Before the tasks**: ghost `42` is `IN_TASK`'s address. -/
def PEnd (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := P181 y g d ∧ g 42 = y.x.it

/-- **Before the pool's dispatch.** -/
def P213 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := PEnd y g d ∧ 2 ≤ y.w ∧ 2 ≤ y.T

/-- **A byte that the head never writes** is as at the entry: clean, off the stack and not `IN_TASK`. -/
theorem Ok.same (hy : Ok y) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs) (hB : BaseG y g)
    (hd : A.dirty = [(0, 0, 224)]) {p : BitVec 64} (hc : Clean y.x p) (hs : ¬ scratchRet y.x.m0 y.x.S p) :
    st.data.dmem.get? p = y.x.m0.dmem.get? p := by
  refine hA.frame p fun h ↦ ?_
  have out : ¬ (y.x.Out p ∨ Unm y.x.m0 p) := fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ hs (outLow h).2) hc.1) (not_unm hc.2.1)
  rcases h with h | h | h
  · rw [hd] at h
    rcases lim_cases (t := []) (by rw [hAr, List.append_nil]) hB (fun q hq ↦ .inl (List.mem_singleton.mp hq)) h with
      h | ⟨h, -⟩ | ⟨_, h, -⟩
    · have := (hy.frameClean h).2
      exact hs (by unfold scratch scratchRet InRange at *; omega)
    · exact absurd h (by decide)
    · cases h
  · exact out h
  · exact out h

/-- A walk that writes only the frame keeps such a byte. -/
theorem Ok.same1 (hy : Ok y) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs) (hB : BaseG y g)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S LF = true)
    {p : BitVec 64} (hs : ¬ scratchRet y.x.m0 y.x.S p) : st1.data.dmem.get? p = st.data.dmem.get? p := by
  refine hm.sameOutside_within hA.wf hw p fun h ↦ ?_
  rcases lim_cases (t := []) (by rw [hAr, List.append_nil]) hB (fun q hq ↦ .inl (List.mem_singleton.mp hq)) h with
    h | ⟨h, -⟩ | ⟨_, h, -⟩
  · have := (hy.frameClean h).2
    exact hs (by unfold scratch scratchRet InRange at *; omega)
  · exact absurd h (by decide)
  · cases h

/-- A word of an `Area` is as at the entry. -/
theorem areaWord {a : BitVec 64} {n : Nat} (ha : Area y.x a n) {d : DataMem}
    (hd : ∀ p, Clean y.x p → ¬ scratchRet y.x.m0 y.x.S p → d.get? p = y.x.m0.dmem.get? p) {o m v : Nat} (ho : o + m ≤ n)
    (h : WordAt y.x.m0.dmem (a + BitVec.ofNat 64 o) m v) : WordAt d (a + BitVec.ofNat 64 o) m v :=
  h.of_agree fun i hi ↦ by
    rw [add_add]
    exact hd _ (ha.clean (Tramp.Run.inRange_add (by omega))) (ha.2.2.2 _ (by omega)).1

/-- **`__tls_get_addr`.** -/
theorem h181_step (hp : Placed code k) (hy : Ok y) (htls : TlsGetAddrSpec y.x.rt y.x.S' y.tb)
    (hplt : PltJmp "__tls_get_addr") (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h181 (P181 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h198 (P198 y) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, h40, h34, hrt, hs⟩ := hA.p
  obtain ⟨hrsp, hrdi, hwr, hok⟩ := chk_181
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w181 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hl := hy.leaf0 hA rfl hB hm (lim := LF) (by decide) hwr
  have hrt1 := hrt.leaf (hm.kept_ro hA.wf) hl
  have hr := rsp_call rfl hB hm hrsp
  have hd : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs .rdi _ hrdi
  have hsame : ∀ p, Clean y.x p → ¬ scratchRet y.x.m0 y.x.S p → st1.data.dmem.get? p = y.x.m0.dmem.get? p :=
    fun p hc h ↦ (hy.same1 hA rfl hB hm hwr h).trans (hy.same hA rfl hB rfl hc h)
  have hoff := areaWord hy.tlsArea hsame (o := 8) (by decide) hy.tlsOff
  have slotIn : ∀ o < 16 * y.w, InRange (g 34) (16 * y.w) (g 34 + BitVec.ofNat 64 o) := fun o ho ↦ Tramp.Run.inRange_add ho
  have hs1 : Slots st1.data.dmem (g 34) (g 33) y.w y.w := hs.keep hl fun o ho hc ↦
    hc.notNew ((hrt.block (slot_mem (by omega)) (slotIn o ho)).imp_left .inl)
  obtain ⟨σ, hpre, hmiss, hpost⟩ := hy.tlsEff hA rfl hB hm hr hrt1
  refine (At2.call hA hm hpc (B := h198) (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ)
    ⟨hpre, by rw [hd]; exact fun i hi ↦ by rw [hsame _ (hy.tlsArea.clean (Tramp.Run.inRange_add hi)) (hy.tlsArea.2.2.2 i hi).1]
                                           exact hy.tlsArea.1 i hi, by rw [hd]; exact hy.tlsArea.2.1,
      .of_sub hy.x.align hr (by decide) (hm.df.trans hdf)⟩ rfl
    (σ := []) (res := [(.rax, 41)]) (resM := []) (p := 11) (lim := LF) (clim := []) (cp := [])
    (Rc := Rc y.x σ (fun _ ↦ False) st1.data) hok fun st2 ⟨⟨σ', hrp, hlv, hrax, hhk⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  obtain ⟨heff, hso, hrt2⟩ := hpost st2 σ' hrp hlv hhk
  have hB' : BaseG y (gC [] [(.rax, 41)] [] (h181.envAt k g st.data) st2.data) := hB.call (by decide)
  have e41 : reg st2.data .rax = y.tb := by
    rw [hrax, hd, hoff.2]; exact BitVec.add_zero _
  refine ⟨heff, (fun c hc ↦ by cases hc), fresh0 rfl, (fun q hq ↦ ?_), hy.bounds (t := []) rfl rfl hB',
    fun a h ↦ (hy.cov' (B := h198) (t := []) (t' := []) rfl rfl hB hB' (by decide) (by decide) (by decide) noWin h).imp_right
      .inl, ⟨⟨⟨hB', h36, h30, hdf2⟩, h31, hext⟩, h40, h34, hrt2, ?_⟩, e41⟩
  · obtain rfl := List.mem_singleton.mp hq
    have hb : (h198.envAt k (gC [] [(.rax, 41)] [] (h181.envAt k g st.data) st2.data) st2.data).base 10 = y.x.it :=
      (Env.base_eq (n := 1) rfl).trans hB'.2.2
    refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) hb).symm
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hy.itEq, ← e41]
    exact add_eval
  · exact hs1.keep hso fun o ho ↦ hmiss (slot_mem (by omega)) _ (slotIn o ho)

/-- **To the tasks**: `IN_TASK` set, the threads counted. -/
theorem h198_step (hp : Placed code k) (hy : Ok y)
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h198 (P198 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h323 (PEnd y) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h213 (P213 y) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, h40, h34, hrt, hs⟩, h41⟩ := hA.p
  have hw := hy.w_lt
  have hT := hy.TLt
  have hB' : BaseG y (gOf σEnd (h198.envAt k g st.data)) := hB.next (by decide)
  have e42 : gOf σEnd (h198.envAt k g st.data) 42 = y.x.it := by
    refine (add_eval (a := .var 41) (b := .label inTaskDtpoffLabel)).trans ?_
    show g 41 + addrOf inTaskDtpoffLabel = _
    rw [h41, hy.itEq]
  -- the facts at both ends
  have fin : ∀ {S : SState} {st1 : MachineState}, Match (h198.envAt k g st.data) S st1.data →
      writesWithin S LT = true → PEnd y (gOf σEnd (h198.envAt k g st.data)) st1.data := fun hm hwr ↦ by
    have hl := hy.leaf0 hA rfl hB hm (lim := LT) (by decide) hwr
    exact ⟨⟨⟨⟨hB', h36, h30, hm.df.trans hdf⟩, h31, hext⟩, h40, h34, hrt.leaf (hm.kept_ro hA.wf) hl,
      hs.keep hl fun o ho hc ↦ hc.notNew ((hrt.block (slot_mem (by omega)) (Tramp.Run.inRange_add ho)).imp_left .inl)⟩, e42⟩
  -- the threads
  obtain ⟨perf, eff, hperf, heff, -, hsum, hT1⟩ := hy.topo
  have harea := hy.ro (topologyLabel, 20) (by decide)
  have hsame := fun p ↦ hy.same hA rfl hB rfl (p := p)
  have hb8 : (h198.envAt k g st.data).base 8 = addrOf topologyLabel :=
    (Env.base_eq (n := 20) rfl).trans (hB.2.1 7 _ rfl)
  have l0 : (h198.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 perf := load_of_wordAt (by
    show WordAt st.data.dmem ((h198.envAt k g st.data).base 8 + BitVec.ofNat 64 0) 8 perf
    rw [hb8]
    exact areaWord harea hsame (by decide) (by rw [BitVec.add_zero]; exact hperf))
  have l8 : (h198.envAt k g st.data).load 8 8 8 = BitVec.ofNat 64 eff := load_of_wordAt (by
    show WordAt st.data.dmem ((h198.envAt k g st.data).base 8 + BitVec.ofNat 64 8) 8 eff
    rw [hb8]
    exact areaWord harea hsame (by decide) heff)
  have eT : (Sym.bin .add .W64 (.load 8 8 8) (.load 8 0 8)).eval (h198.envAt k g st.data) = BitVec.ofNat 64 y.T := by
    rw [add_eval]
    show (h198.envAt k g st.data).load 8 8 8 + (h198.envAt k g st.data).load 8 0 8 = _
    rw [l0, l8, ← BitVec.ofNat_add, hsum, Nat.add_comm]
  have hc1 := ult_eval (env := h198.envAt k g st.data) (b := .lit 1) eT rfl hT (by decide)
  have hc2 := eq_eval (env := h198.envAt k g st.data) (b := .lit 1) eT rfl hT (by decide)
  have hcw := ult_eval (env := h198.envAt k g st.data) (a := .var 30) (b := .lit 2) h30 rfl (by omega) (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w198 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨_, hy.edge hA (B := h323) (t := []) (t' := []) rfl rfl hB hm hpc chk_198.1 (by decide) rfl
      (by decide) (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq) (fin hm (edge_within chk_198.1))⟩)
  · exact .done _ (.inl ⟨_, hy.edge hA (B := h323) (t := []) (t' := []) rfl rfl hB hm hpc chk_198.2.1 (by decide) rfl
      (by decide) (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq) (fin hm (edge_within chk_198.2.1))⟩)
  · refine .done _ (.inr ⟨_, hy.edge hA (B := h213) (t := []) (t' := []) rfl rfl hB hm hpc chk_198.2.2 (by decide) rfl
      (by decide) (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq)
      ⟨fin hm (edge_within chk_198.2.2), ?_, ?_⟩⟩)
    · have h := hcw.symm.trans hc.2.1
      rw [decide_eq_false_iff_not] at h; omega
    · have h : ((SBool.cmp .ult .W64 _ (.lit 1)).eval (h198.envAt k g st.data) ||
          (SBool.cmp .eq .W64 _ (.lit 1)).eval (h198.envAt k g st.data)) = false := hc.1
      rw [hc1, hc2, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h
      omega

/-! ## The entry -/

/-- The ghosts at the entry. -/
def headG (y : Ctx) (j : Nat) : BitVec 64 :=
  if j = 47 then y.x.it else if h : 18 ≤ j ∧ j - 18 < labR.length then addrOf labR[j - 18].1 else fixedG y.x.m0 224 j

theorem headG_low {j : Nat} (h : j < 18) : headG y j = fixedG y.x.m0 224 j := by
  unfold headG
  rw [ite_eq_right (by omega), dite_eq_right (by omega)]

theorem headG_base : BaseG y (headG y) := by
  refine ⟨headG_low (by decide), fun r q hr ↦ ?_, rfl⟩
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  have h9 : r < 9 := hlt
  unfold headG
  rw [ite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
  simp only [show 18 + r - 18 = r by omega]

/-- Two regions, one not read only, are apart. -/
theorem Ok.regApart (hy : Ok y) {r r' : Nat} {b b' : BitVec 64} {n n' : Nat} (hr : r ∉ h0.ro) (hne : r ≠ r')
    (hb : (h0.regions (headG y))[r]? = some (b, n)) (hb' : (h0.regions (headG y))[r']? = some (b', n')) :
    Apart b n b' n' := by
  have hlt : ∀ {r : Nat} {q}, (h0.regions (headG y))[r]? = some q → r < 11 := fun h ↦ (List.getElem?_eq_some_iff.mp h).1
  have hB := headG_base (y := y)
  -- the frame and a region off the stack
  have fr : ∀ {a : BitVec 64} {m : Nat}, 0 < m → (∀ j < m, ¬ scratchRet y.x.m0 y.x.S (a + BitVec.ofNat 64 j)) →
      Apart y.x.fr 232 a m := fun hm ha ↦
    Tramp.Run.apart_of_ne (by decide) hm fun i hi j hj e ↦ ha j hj (e ▸ (hy.x.frameByte hi).2.1)
  have lab : ∀ {r : Nat} {q : Label × Nat}, labR[r]? = some q → 0 < q.2 := fun h ↦ by
    have : ∀ q ∈ labR, 0 < q.2 := by decide
    exact this _ (List.mem_of_getElem? h)
  have it : ∀ {r : Nat} {q : Label × Nat}, labR[r]? = some q → Apart y.x.it 1 (addrOf q.1) q.2 := fun {r q} h ↦ by
    cases r with
    | zero =>
      obtain rfl : ("malloc@GOTPCREL", 8) = q := Option.some.inj h
      exact Tramp.Run.apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
        hy.x.itArea.2.2.1 _ malloc_mem j hj (e ▸ Tramp.Run.inRange_add hi)
    | succ r => exact hy.itRo q (List.mem_of_getElem? (i := r) h)
  have ro : ∀ r, 1 ≤ r → r < 10 → r ∈ h0.ro := by decide
  rcases reg_cases (t := []) rfl hB (hlt hb) hb with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, -⟩ | ⟨rfl, rfl, rfl⟩
  · rcases reg_cases (t := []) rfl hB (hlt hb') hb' with ⟨rfl, -⟩ | ⟨-, -, q, hq, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact absurd rfl hne
    · exact fr (lab hq) fun j hj ↦ (hy.labByte hq hj).2.2
    · exact fr (by decide) fun j hj ↦ (hy.x.itArea.2.2.2 j hj).1
  · exact absurd (ro r h1 h2) hr
  · rcases reg_cases (t := []) rfl hB (hlt hb') hb' with ⟨-, rfl, rfl⟩ | ⟨-, -, q, hq, rfl, rfl⟩ | ⟨rfl, -⟩
    · exact (fr (by decide) fun j hj ↦ (hy.x.itArea.2.2.2 j hj).1).symm
    · exact it hq
    · exact absurd rfl hne

/-- **The entry is at its cut.** -/
theorem head_at (hy : Ok y) :
    At2 k y.x.m0 224 y.x.Out (Hx y) h0 (P0 y) (headG y) ⟨y.x.m0, Host.addrOf k⟩ (rtRel y.x.own) := by
  have hB := headG_base (y := y)
  have hlt : ∀ {r : Nat} {q}, (h0.regions (headG y))[r]? = some q → r < 11 := fun h ↦ (List.getElem?_eq_some_iff.mp h).1
  have byte := fun {r b n} (hb : (h0.regions (headG y))[r]? = some (b, n)) {i} (hi : i < n) ↦
    hy.regByte (c := h0) (t := []) rfl hB (hlt hb) hb hi
  have hf := hy.x.fr_toNat
  have hbase : headG y 17 + BitVec.ofNat 64 224 = rspOf y.x.m0 := by
    rw [hB.1]; exact BitVec.sub_add_cancel _ _
  have hreg : ∀ r : Reg64, headG y r.idx = y.x.m0.regs.get64 r := fun r ↦
    (headG_low (by cases r <;> decide)).trans (fixedG_reg y.x.m0 224 r)
  have bs : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (h0.regions (headG y))[r]? = some (b, n) →
      (h0.envAt k (headG y) y.x.m0).base r = b := fun h ↦ Env.base_eq (env := h0.envAt k (headG y) y.x.m0) h
  have lb : ∀ {r : Nat} {q : Label × Nat}, labR[r]? = some q →
      (h0.envAt k (headG y) y.x.m0).base (r + 1) = addrOf q.1 := fun {r q} h ↦ by
    have hr : r < 9 := (List.getElem?_eq_some_iff.mp h).1
    refine (bs (n := q.2) ?_).trans (hB.2.1 r _ h)
    rw [Cut.regions_get]
    match r, hr, h with
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h | 5, _, h | 6, _, h | 7, _, h | 8, _, h =>
      obtain rfl := Option.some.inj h
      rfl
  refine ⟨rfl, ⟨hreg, headG_low (by decide), hbase⟩, ⟨fun r b n hb ↦ ?_, fun r b n hb i hi ↦ (byte hb hi).2.1,
      fun r r' b b' n n' hr hne hb hb' ↦ hy.regApart hr hne hb hb'⟩,
    Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
      (hy.bounds (t := []) rfl rfl hB), Kept.toRel (Kept.refl _), SameOutside.refl _ _,
    fun r b n hb _ i hi ho ↦ ho.elim (byte hb hi).2.2 (byte hb hi).1, (fun r hr ↦ by cases hr),
    ⟨hB, hy.x.rtNow0, hy.df⟩⟩
  · rcases reg_cases (t := []) rfl hB (hlt hb) hb with ⟨-, rfl, rfl⟩ | ⟨-, -, q, hq, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hf.2.2
    · exact hy.labNoWrap hq
    · exact hy.x.itArea.2.1
  · simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf y.x.m0 = (h0.envAt k (headG y) y.x.m0).base 0 + BitVec.ofInt 64 224
      rw [← hbase]; rfl
    all_goals exact (hreg _).symm
  · have wd : ∀ {a : BitVec 64} {n v : Nat}, WordAt y.x.m0.dmem a n v → n ≤ 8 → v < 2 ^ 64 → ∀ i < n,
        y.x.m0.dmem.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 v) i) := fun {a n v} h hn hv i hi ↦ by
      rw [Tramp.Run.byteOf_eq]
      have := h.byte hi
      rwa [show v = (BitVec.ofNat 64 v).toNat by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]] at this
    have pl : ∀ {r o v : Nat} {l : Label} {n : Nat}, labR[r]? = some (l, n) → (l, o, v) ∈ poolVals → v < 2 ^ 64 → ∀ i < 8,
        y.x.m0.dmem.get? ((h0.envAt k (headG y) y.x.m0).base (r + 1) + BitVec.ofNat 64 (o + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 v) i) := fun {r o v l n} hl hv hlt i hi ↦ by
      rw [lb hl, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact wd (hy.pools _ hv) (by decide) hlt i hi
    simp only [h0, roWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show y.x.m0.dmem.get? (headG y 17 + BitVec.ofNat 64 (224 + i)) = some (Sym.byteOf (headG y 16) i)
      have hmap : Mapped y.x.m0.dmem (rspOf y.x.m0) 8 := fun j hj ↦ by
        have := (byte (r := 0) (b := headG y 17) (n := 232) rfl (i := 224 + j) (by omega)).2.1
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hbase] at this
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hbase, headG_low (by decide)]
      exact get?_of_word hmap hi
    · have e : (h0.envAt k (headG y) y.x.m0).base 10 = y.x.it := bs (n := 1) rfl
      show y.x.m0.dmem.get? ((h0.envAt k (headG y) y.x.m0).base 10 + BitVec.ofNat 64 (0 + i)) = _
      rw [e, Nat.zero_add]
      exact wd hy.itZero (by decide) (by decide) i hi
    · have e : (h0.envAt k (headG y) y.x.m0).base 1 = gotAddr "malloc" := lb (r := 0) rfl
      show y.x.m0.dmem.get? ((h0.envAt k (headG y) y.x.m0).base 1 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! "malloc").toBitVec i)
      rw [e, Nat.zero_add, Tramp.Run.byteOf_eq]
      exact (hy.x.rtAt.2.2.1 _ malloc_mem).1.byte hi
    · exact pl (r := 1) (o := 0) (v := 0) rfl (by decide) (by decide) i hi
    · exact pl (r := 1) (o := 8) (v := 1) rfl (by decide) (by decide) i hi
    · exact pl (r := 1) (o := 16) (v := 2) rfl (by decide) (by decide) i hi
    · exact pl (r := 1) (o := 24) (v := 3) rfl (by decide) (by decide) i hi
    · exact pl (r := 2) (o := 0) (v := 102400) rfl (by decide) (by decide) i hi
    · exact pl (r := 3) (o := 0) (v := 409600) rfl (by decide) (by decide) i hi
    · exact pl (r := 4) (o := 0) (v := 819200) rfl (by decide) (by decide) i hi
    · exact pl (r := 5) (o := 0) (v := 1228800) rfl (by decide) (by decide) i hi
    · exact pl (r := 6) (o := 0) (v := 16) rfl (by decide) (by decide) i hi
    · obtain ⟨_, _, -, -, h, -⟩ := hy.topo
      have e : (h0.envAt k (headG y) y.x.m0).base 8 = addrOf topologyLabel := lb (r := 7) rfl
      show y.x.m0.dmem.get? ((h0.envAt k (headG y) y.x.m0).base 8 + BitVec.ofNat 64 (16 + i)) = _
      rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact wd h (by decide) (by decide) i hi
  · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
    show (h0.envAt k (headG y) y.x.m0).base (1 + j) = _
    rw [Nat.add_comm]
    exact lb (q := labR[j]) (List.getElem?_eq_getElem hj)

/-- **`from_committed` up to the tasks.** -/
theorem head_run (hp : Placed code k) (hy : Ok y) (hms : MallocSpec y.x.rt y.x.S')
    (htls : TlsGetAddrSpec y.x.rt y.x.S' y.tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h323 (PEnd y) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h213 (P213 y) g' st' (rtRel y.x.own)) ⟨y.x.m0, Host.addrOf k⟩ := by
  let Q : MachineState → Prop := fun st' ↦ AtStop st' ∨
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h323 (PEnd y) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h213 (P213 y) g' st' (rtRel y.x.own)
  have stp : ∀ {st}, AtStop st → Eventually (step1 Host.exe) Q st := fun h ↦ .done _ (.inl h)
  have f181 : ∀ {st}, (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h181 (P181 y) g' st (rtRel y.x.own)) →
      Eventually (step1 Host.exe) Q st := fun ⟨_, h⟩ ↦
    (h181_step hp hy htls hplt h).bind fun _ ⟨_, h⟩ ↦ (h198_step hp hy h).mono fun _ h ↦ .inr h
  have f171 : ∀ {st i}, (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y i) g' st (rtRel y.x.own)) →
      Eventually (step1 Host.exe) Q st := fun ⟨_, h⟩ ↦ (scal_loop hp hy _ _ _ _ (Nat.le_refl _) h).bind fun _ h ↦ f181 h
  have f66 : ∀ {st}, (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h66 (P66 y) g' st (rtRel y.x.own)) →
      Eventually (step1 Host.exe) Q st := fun ⟨_, h⟩ ↦
    (h66_step hp hy hms h).bind fun _ h ↦ h.elim f181 fun ⟨_, h⟩ ↦
      (h76_step hp hy h).bind fun _ h ↦ h.elim stp fun h ↦ h.elim (fun ⟨_, h⟩ ↦
        (h98_step hp hy h).bind fun _ ⟨_, h⟩ ↦ (vec_loop hp hy _ _ _ _ (Nat.le_refl _) h).bind fun _ h ↦ f171 h) f171
  exact (h0_step hp hy (head_at hy)).bind fun _ ⟨_, h⟩ ↦ (h22_step hp hy h).bind fun _ ⟨_, h⟩ ↦
    (h29_step hp hy hms h).bind fun _ h ↦ h.elim f66 fun ⟨_, h⟩ ↦ (h58_step hp hy h).bind fun _ h ↦ h.elim stp f66

end

end

end ProverAsm.Witness.X64.FromCommitted.Head

#guard_axioms ProverAsm.Witness.X64.FromCommitted.Head.head_run
