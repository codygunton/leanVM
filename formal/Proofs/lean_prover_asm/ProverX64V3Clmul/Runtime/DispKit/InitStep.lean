module

public import ProverX64V3Clmul.Runtime.DispKit.InitInv

/-!
# Inline pool dispatches: from `POOL`'s test through its setup to the lock (x86-64)

`PoolInitOf W`, `PoolEndsOf W`: the setup's contract with the address of the new pool in `W`; `poolSetup_step_of`: `poolSetup_step` with it.

`poolSetup_step`: from `POOL`'s test before the setup (`AtPoolU`, two tasks and two threads at least) with
the head's facts before the setup (`HeadInvU`), under the setup's contract with the direction flag
(`PoolInitIn`), to a stop or the lock's directive: `AtPoolT` there for the context the setup made
(`initCtx`), from a head's data `d'` (`SetupHead`: the head's registers and flag, the setup's memory
with `IN_TASK` clear, `HeadInv` there). With `disp_spec_atK` this runs the dispatch to its end.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Trace (apart_of_not_inRange)

@[expose] public section

/-- A symbolic value that is a register. -/
def isReg : Sym → Bool
  | .reg _ => true
  | _ => false

/-- **The site's numbers the setup's step reads**: the registers `kr` the walks to the lock keep are
callee-saved and hold those the head's walk names (`rs`, each a register) and the job's environment
register; the head's slots hold `IN_TASK`'s address (their values do not depend on the pool). -/
def setupKrOk (K : DispSite) (rs : List (Reg64 × Sym)) (kr : List Reg64) : Bool :=
  kr.all (fun r ↦ calleeSaved r) && rs.all (fun r ↦ isReg r.2 && regIn kr r.1) &&
    K.hslots.all (fun s ↦ decide (s.2.2 = .it)) && K.dataR.all fun r ↦ regIn kr r

/-- **`PoolInitIn` with the address of the new pool in `W`.** -/
def PoolInitOf [Host] (W : BitVec 64 → Prop) (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T, CallOrStop Stp (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp ∧ W p) ∧ m'.df = false)

/-- **`PoolEnds` with it**: at each stack of at least `rt.budget` where the setup has its trusted contract. -/
structure PoolEndsOf [Host] (W : BitVec 64 → Prop) (E : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  run : ∀ {S : Nat}, rt.budget ≤ S → PoolInitSpec rt S tb off → PoolInitIn AtStop rt S tb off → PoolInitOf W E rt S tb off

section
variable [Kraken.Labels]

/-- **The head's data after the setup**, from the head's `d0`, the runtime `σ` and the dispatcher's
lines `line` there: the registers and the flag `d0`'s; `HeadInv` for the context the setup made; data
memory kept but for the runtime's own; memory changed only at the head's walk's frame bytes, the callees' stack, the
statics the setup writes (`PoolWrites`), the runtime's memory and unmapped bytes; the pool's memory the runtime's or
unmapped before; the runtime owns nothing new but unmapped bytes and keeps its live blocks. `post` is the setup's whole postcondition, from its call
`m` to its return `m'`: the users take the threads' facts from it. -/
structure SetupHead (K : DispSite) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat)
    (d0 : MachineData) (σ' : RtState) (p wp : BitVec 64) (d' : MachineData) : Prop where
  regs : d'.regs = d0.regs
  df : d'.df = d0.df
  inv : HeadInv K (initCtx c p wp σ'.tls) σ' (initLines line) d'
  kept : KeptOff σ.own d0.dmem d'.dmem
  same : SameOutside d0.dmem d'.dmem (fun q ↦ (HeadW K c q ∧ q ≠ c.X.it) ∨ InRange c.lo (c.S - 8) q ∨
    PoolWrites (σ.tls 0) c.X.T q ∨ σ.own q ∨ (d0.dmem.get? q).isNone)
  fresh : ∀ q, PoolMem p wp c.X.T d'.dmem q → σ.own q ∨ (d0.dmem.get? q).isNone
  own : ∀ q, σ'.own q → σ.own q ∨ (d0.dmem.get? q).isNone
  live : KeepsLive σ σ'
  post : ∃ S m m', S + 8 ≤ c.S ∧ rspOf m = c.base + 8#64 ∧ m.df = false ∧ Kept d0.dmem m.dmem ∧ SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) ∧
    PoolInitPost c.rt S c.X.off σ c.X.T m m' σ' p wp ∧ ∀ q, q ≠ c.X.it → d'.dmem.get? q = m'.dmem.get? q

end

end

public section

/-- Each address is allowed. -/
theorem PoolInitIn.of_true [Host] {Stp : MachineState → Prop} {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitIn Stp rt S tb off) : PoolInitOf (fun _ ↦ True) Stp rt S tb off := fun σ T m hm ↦
  (h σ T m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, ⟨σ', p, wp, h3⟩, h4⟩ ↦ ⟨h1, h2, ⟨σ', p, wp, h3, trivial⟩, h4⟩

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat} {σ : RtState} {line : BitVec 64 × Nat} {d0 : MachineData}

/-- **A frame byte off the head's walk's writes** is the head's after the setup. -/
theorem SetupHead.frame (hU : HeadInvU K c σ line d0)
    (hE : PoolSetupHead K c σ line d0) {σ' : RtState} {p wp : BitVec 64}
    {d' : MachineData} (h : SetupHead K c σ line d0 σ' p wp d')
    {q : BitVec 64} (hq : InRange c.base K.fsz q) (hw : ¬ HeadW K c q) :
    d'.dmem.get? q = d0.dmem.get? q := by
  have hs := hU.fr.frame_stk hq
  refine h.same q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx | hx
  · exact hw hx.1
  · have h1 := (hU.fr.out_stack hx).2
    have := hU.fr.top
    have := hU.fr.f16
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    omega
  · exact (hE.offWrites hU q hx).1 hs
  · exact hU.stkOwn q hs hx
  · exact not_isNone_of_isSome (hU.stkMapped q hs) hx

/-- **`poolSetup_step` with the address of the new pool in `W`.** -/
theorem poolSetup_step_of {W : BitVec 64 → Prop} {Stp : MachineState → Prop} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts cuts' : List Nat}
    {s back s' : Nat} {kr : List Reg64} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS K.fsz) = some lv)
    (hok : initOk poolInitLabel kr back lv = true)
    (hw' : run code jt cuts' back (callS K.fsz) = some lv') (hok' : jmpOk s' kr lv' = true)
    (hkr : setupKrOk K rs kr = true) (hsl : slotsOk K = true) (hhs : hslotsOk K = true)
    {S : Nat} (hS : S + 8 ≤ c.S) (hinit : PoolInitOf W Stp c.rt S (c.X.tbs 0) c.X.off)
    (hU : HeadInvU K c σ line d0) (hE : PoolSetupHead K c σ line d0)
    {st : MachineState} (h : AtPoolU K rs k c s n d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ' p wp d',
      SetupHead K c σ line d0 σ' p wp d' ∧ W p ∧
      AtPoolT K s' rs k (initCtx c p wp σ'.tls) n d' st') st := by
  have hf := hU.fr
  have hoff := hE.offWrites hU
  have := hf.top; have := hf.f16; have := hf.lo; have := hf.S8
  simp only [setupKrOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hkr
  obtain ⟨⟨⟨hsv, hrs⟩, hit⟩, hdat⟩ := hkr
  have hstF : ∀ q, InRange c.base K.fsz q → K.Stk c q := fun q hq ↦ hf.frame_stk hq
  have hlow : ∀ q, InRange c.base 16 q → InRange c.base K.fsz q := fun q hq ↦ low_frame hf hq
  -- `POOL`'s bytes at its test.
  have hPst : ∀ i < 12, InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ inRange_of_lt _ (by omega)
  have hsm1 : SameOutside d0.dmem st.data.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) := fun q hq ↦
    h.keep.same q fun hx ↦ hx.elim (fun e ↦ hq (.inr e)) fun hin ↦ hq (.inl (hstF q hin))
  have hap : Apart c.base K.fsz (addrOf poolLabel) 12 :=
    apart_of_not_inRange (by omega) (by decide) fun i hi hin ↦
      (hU.poolOff _ (hPst i hi)).1 (hstF _ hin)
  refine Eventually.bind (init_step hp hw hok hw' hok' (Stp := Stp)
    (P := PoolInitPre c.rt S σ c.X.T (c.X.tbs 0) c.X.off)
    (Q := fun m m' ↦ (∃ σ' p wp, PoolInitPost c.rt S c.X.off σ c.X.T m m' σ' p wp ∧ W p) ∧
      m'.df = false) (hinit σ c.X.T)
    (fun m m' hq q hin ↦ by obtain ⟨⟨_, _, _, hq⟩, -⟩ := hq; exact hq.1.1.keptOff q (hU.stkOwn q (hstF q hin)))
    (by omega) hf.frame_nw h.pc
    h.rsp (fun i hi ↦ h.keep.kept _ (hU.stkMapped _ (hf.frame_stack hi))) hU.pub.poolNw
    (fun i hi ↦ h.keep.kept _ (hU.poolMap i (by omega))) hap (hU.uninit_of hsm1)
    fun m hA ↦
      have hk : Kept d0.dmem m.dmem := fun q hq ↦ hA.kept q (h.keep.kept q hq)
      have hs : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) := fun q hq ↦
        (hA.same q fun h16 ↦ hq (.inl (hstF q (hlow q h16)))).trans (hsm1 q hq)
      hE.pre S m hS hk hs hA.rsp (hA.df.trans h.df)) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨m, m', hA, ⟨⟨σ', p, wp, hpost, hWp⟩, hdf'⟩, hpc1, hrsp1, hmem1, hregs1, hdf1⟩
  · exact .done _ (.inl h1)
  have hkm : Kept d0.dmem m.dmem := fun q hq ↦ hA.kept q (h.keep.kept q hq)
  have hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it) := fun q hq ↦
    (hA.same q fun h16 ↦ hq (.inl (hstF q (hlow q h16)))).trans (hsm1 q hq)
  have hs2 := hpost.call.2.2.2.1
  -- The head's data after the setup: the setup's memory with `IN_TASK` clear.
  obtain ⟨dd, hd0, hd1⟩ := exists_set m'.dmem c.X.it 0
  have hInv := hU.headInv_of_init hkm hsm (fun q hq ↦ (callee_low hf hA.rsp hS hq).elim
    (fun h16 ↦ hstF q (hlow q h16)) fun hlo ↦ (hf.out_stack hlo).1) (d' := { d0 with dmem := dd })
    hE hpost hd0 hd1
  have hitF : ∀ q, InRange c.base K.fsz q → q ≠ c.X.it := fun q hq e ↦ hU.it_stk (e ▸ hstF q hq)
  -- What the setup keeps: a byte off its stack, the statics it writes, the runtime's memory, mapped at the head.
  have hk2 : ∀ q, (d0.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange c.base 16 q →
      ¬ InRange c.lo (c.S - 8) q → ¬ PoolWrites (σ.tls 0) c.X.T q →
      m'.dmem.get? q = st.data.dmem.get? q := fun q hs ho h16 hlo hpl ↦ (hs2 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact ho hx
    · exact (callee_low hf hA.rsp hS hx).elim h16 hlo
    · exact hpl hx
    · exact not_isNone_of_isSome (hkm q hs) hx).trans (hA.same q h16)
  have hnoneO : ∀ q, (m.dmem.get? q).isNone → (d0.dmem.get? q).isNone := fun q ↦ isNone_of_kept hkm
  have hpool : ∀ q, PoolMem p wp c.X.T dd q → q ≠ c.X.it := fun q hq e ↦
    (hInv.pool h.T2).itApart (e ▸ hq)
  have hkd : KeptOff σ.own d0.dmem dd := fun q ho hq ↦ by
    by_cases hi : q = c.X.it
    · rw [hi, hd0]; rfl
    · rw [hd1 q hi]; exact hpost.1.keptOff q ho (hkm q hq)
  refine .done _ (.inr ⟨σ', p, wp, { d0 with dmem := dd }, ⟨rfl, rfl, hInv, hkd, fun q hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ (hpost.2.2.1 q hq).imp_right (hnoneO q), hpost.2.2.2.1,
    ⟨S, m, m', hS, hA.rsp, hA.df.trans h.df, hkm, hsm, hpost, hd1⟩⟩, hWp, ?_⟩)
  · -- memory since the head
    by_cases hi : q = c.X.it
    · subst hi
      exact hd0.trans (by
        have hw := hU.pub.inTask.1 0 (by decide)
        have h0 := ProverX64V3Clmul.Runtime.wordOf_zero_byte hU.pub.inTask.2 (i := 0) (by decide)
        rw [show c.X.it + BitVec.ofNat 64 0 = c.X.it from BitVec.add_zero _] at hw h0
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hw
        rw [hb, Option.getD_some] at h0
        rw [hb, h0])
    · have hnone : ¬ (d0.dmem.get? q).isNone := fun hx ↦ hq (.inr (.inr (.inr (.inr hx))))
      have hs : (d0.dmem.get? q).isSome := by
        cases hx : d0.dmem.get? q with
        | none => rw [hx] at hnone; exact absurd rfl hnone
        | some _ => rfl
      have hnW : ¬ HeadW K c q := fun hx ↦ hq (.inl ⟨hx, hi⟩)
      refine (hd1 q hi).trans ((hk2 q hs (fun hx ↦ hq (.inr (.inr (.inr (.inl hx)))))
        (fun hx ↦ hnW (.inr (.inl hx))) (fun hx ↦ hq (.inr (.inl hx)))
        fun hx ↦ hq (.inr (.inr (.inl hx)))).trans ?_)
      by_cases hin : InRange c.base K.fsz q
      · exact h.keep.frame q hnW hin
      · exact h.keep.same q fun hx ↦ hx.elim hi hin
  · -- the pool's memory
    have hpm := ProverX64V3Clmul.Runtime.poolMem_congr (p := p) (wp := wp) (T := c.X.T) (d := m'.dmem)
      (d' := dd) (fun q hq ↦ hd1 q (hpool q ⟨h.T2, .inr (.inl hq)⟩)) q
    exact (hpost.2.2.2.2.2.2.2.2.1 q (.inl (hpm.mp hq))).1.imp_right (hnoneO q)
  · -- at the lock
    have hregs : ∀ r ∈ kr, reg st1.data r = reg st.data r := fun r hr ↦
      (hregs1 r hr).trans ((hpost.1.1.1 r (hsv r hr)).trans (hA.regs r hr))
    have hitS : (d0.dmem.get? c.X.it).isSome := hU.mapped _ sharedU_it
    refine ⟨hpc1, h.n2, h.T2, hrsp1, hdf1.trans hdf', ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, ?_,
      fun q hq hin ↦ ?_, fun s hs ↦ ?_⟩, fun q _ hq ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hmem1 q]
      by_cases hi : q = c.X.it
      · subst hi; exact hpost.1.keptOff _ hU.pub.itOwn (hkm _ hitS)
      · rw [← hd1 q hi]; exact hq
    · rw [hmem1 q, hd1 q fun e ↦ hq (.inl e)]
    · rw [hmem1]
      exact (hk2 _ hitS hU.pub.itOwn (fun hx ↦ hitF _ (hlow _ hx) rfl)
        (fun hx ↦ hU.it_stk (hf.out_stack hx).1) fun hx ↦ (hoff _ hx).2.1 rfl).trans h.keep.it
    · rw [hmem1 q, hd1 q (hitF q hin)]
    · have hs' := of_decide_eq_true (List.all_eq_true.mp hhs s hs)
      have hb := of_decide_eq_true (List.all_eq_true.mp hsl s hs')
      have hv := hit s hs
      have hw0 := h.keep.slots s hs
      rw [hv] at hw0 ⊢
      refine WordAt.of_agree hw0 fun i hi ↦ ?_
      rw [add_add_ofNat]
      have ho : s.1 + i < K.fsz := by omega
      obtain ⟨f1, f2, f3⟩ := frame_hi hf (o := s.1 + i) (by omega) ho
      exact (hmem1 _).trans (hk2 _ (hU.stkMapped _ f1) (hU.stkOwn _ f1) f2 f3
        fun hx ↦ (hoff _ hx).1 f1)
    · rw [hmem1 q, hd1 q (hpool q hq)]
    · have h2 := hrs r hr
      refine (hregs r.1 (regIn_iff.mp h2.2)).trans ((h.regs r hr).trans ?_)
      obtain ⟨r1, v⟩ := r
      cases v with
      | reg x => rfl
      | _ => simp [isReg] at h2
    · have hr' : K.dataR = some r := hr
      rw [hr'] at hdat
      exact (hregs r (regIn_iff.mp hdat)).trans (h.dat r hr')

/-- **`POOL`'s setup from its test to the lock** (`s` to `s'`, the call returning to `back`). -/
theorem poolSetup_step {Stp : MachineState → Prop} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts cuts' : List Nat}
    {s back s' : Nat} {kr : List Reg64} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS K.fsz) = some lv)
    (hok : initOk poolInitLabel kr back lv = true)
    (hw' : run code jt cuts' back (callS K.fsz) = some lv') (hok' : jmpOk s' kr lv' = true)
    (hkr : setupKrOk K rs kr = true) (hsl : slotsOk K = true) (hhs : hslotsOk K = true)
    {S : Nat} (hS : S + 8 ≤ c.S) (hinit : PoolInitIn Stp c.rt S (c.X.tbs 0) c.X.off)
    (hU : HeadInvU K c σ line d0) (hE : PoolSetupHead K c σ line d0)
    {st : MachineState} (h : AtPoolU K rs k c s n d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ' p wp d',
      SetupHead K c σ line d0 σ' p wp d' ∧
      AtPoolT K s' rs k (initCtx c p wp σ'.tls) n d' st') st :=
  (poolSetup_step_of hp hw hok hw' hok' hkr hsl hhs hS hinit.of_true hU hE h).mono fun _ h ↦ h.imp_right fun ⟨σ', p, wp, d', h1, _, h2⟩ ↦ ⟨σ', p, wp, d', h1, h2⟩

end

#guard_axioms poolSetup_step_of
#guard_axioms poolSetup_step

end ProverX64V3Clmul.DispKit
