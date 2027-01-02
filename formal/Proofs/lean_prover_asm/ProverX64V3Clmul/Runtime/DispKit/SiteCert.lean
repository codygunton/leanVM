module

public import ProverX64V3Clmul.Runtime.DispKit.OpenDisp
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit

/-!
# Inline pool dispatches: a site's certificates for the pool's contract (x86-64)

The pool's contract takes a dispatch from the store that opens it (`DispatchAt`). What it asks of the site's code is decided by two checkers:
`Open.check` for the window from that store to `drain`'s call, with the wake loop, and `Quiet.check` for the wait after it.

- `SiteCert`: the numbers of a site whose frame has no slot that the window or the wait reads; `SiteCert.Ok`: its checks;
- `SiteCert.view`: the sequential view of `drain`'s call; `SiteCert.facts`: `OpenFacts` there, from the lock's walk to the opening (`AtCore`);
- `SiteCert.dispatchAt`: **the site is a dispatch** for the pool's contract, for any job of the site; `SiteCert.out`: the registers when its wait is over;
- `SiteCert.open_stepK`: the lock's walk to the opening, with the registers that it leaves alone.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **A site's window and wait**: `cert` the window's certificate, `opn` the store that opens the dispatch, `fuel` for the checker's runs, `pR` the
register that holds the pool, `keep` the callee-saved registers that the site reads after the wait, `len` the wait's directives from `drain`'s return on and `over` the one among them where the wait is over;
`kn` the callee-saved registers that hold a number at `drain`'s call which the wait uses, as the bit that closes `Pool::entry`. -/
structure SiteCert where
  cert : Open.Cert
  opn : Nat
  fuel : Nat
  pR : Reg64
  keep : List Reg64
  len : Nat
  over : Nat
  kn : List (Reg64 × Nat) := []

/-- Comparing registers decides their equality. -/
theorem reg_of_beq {a b : Reg64} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem mem_of_lookup {l : List (Reg64 × Nat)} {r : Reg64} {n : Nat} (h : l.lookup r = some n) : (r, n) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · next e => rw [reg_of_beq e, ← Option.some.inj h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

namespace SiteCert
variable (C : SiteCert) (code : List Directive)

/-- `drain`'s return. -/
abbrev ret : Nat := C.cert.call + 1

/-- At the read of a worker's flag. -/
def head : Open.St := Open.cutOf C.cert code C.fuel C.opn (Open.openSt C.pR [] C.cert)

/-- The callee-saved registers at `drain`'s call. -/
def fin : Open.Vals := Open.finalsOf C.cert code C.fuel [] (C.head code)

/-- The wait's directives, and the checker's states there. -/
def waitCode : List Directive := (code.drop C.ret).take C.len
def table : List (Nat × Quiet.AS) := Quiet.table C.pR [] (C.waitCode code) C.over (Quiet.start C.kn)

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) := (.rsp, .ini .rsp 0) :: (C.pR :: C.keep).map fun r ↦ (r, .ini r 0)

/-- **The checks.** -/
structure Ok : Prop where
  own : C.cert.rd = [] ∧ C.cert.wr = []
  check : Open.check C.cert (C.fin code) code (C.head code) C.fuel C.opn (Open.openSt C.pR [] C.cert) = true
  fixed : (C.fin code).fixed C.cert = true
  pool : (C.fin code).regs.lookup C.pR = some (.var 1)
  callee : ∀ r ∈ C.pR :: C.keep, r ∈ Open.callee
  kept : (C.keep.all fun r ↦ decide ((C.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true
  wait : Quiet.check C.pR [] (C.waitCode code) C.over (Quiet.start C.kn) = true
  regs : (C.table code).all (fun x ↦ decide (x.1 ≤ C.over) && (decide (x.1 ≠ C.over) || (decide (x.2.ph = .waited) &&
    C.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true
  known : (C.kn.all fun x ↦ Open.callee.any (· == x.1) && decide ((C.fin code).regs.lookup x.1 = some (.lit x.2))) = true := by rfl
  last : 0 < C.over ∧ Quiet.isInstr (C.waitCode code)[C.over - 1]? = true

/-- The site at the opening `o`, for the window's check, `Sd` bytes of stack for the claims. -/
def ctx [Kraken.Labels] (c : DispCtx) (Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := c.X.p
  wp := c.X.wp
  F := c.base + 16#64
  T := c.X.T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem c.X.p 8)
  thr := thr
  C := C.cert
  m := o

/-- **The sequential view of `drain`'s call** from the opening `o`: the generation one more, `Pool::entry` `0`, the call's return address. -/
def view [Host] (k : Nat) (c : DispCtx) (Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (C.ctx c Sd thr o).view (C.fin code) (Host.addrOf (k + C.ret)) o

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev wait (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, C.pR, []⟩

/-- The site's states between the opening and the call. -/
def Before [Host] (k : Nat) (c : DispCtx) (Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((C.ctx c Sd thr o).seen (C.fin code) (Host.addrOf (k + C.ret)) o) (C.fin code) code k (C.head code) C.fuel r st

/-- The site's states from the call's return to the end of the wait. -/
abbrev After [Host] (k : Nat) (c : DispCtx) (m : MachineData) : MachineState → Prop := Quiet.Inv (C.wait c.X.p m) (k + C.ret) (C.table code)

end SiteCert

end

public section

namespace SiteCert
variable {C : SiteCert} {code : List Directive}

theorem Ok.ne (hC : C.Ok code) {r : Reg64} (hr : r ∈ C.pR :: C.keep) : r ≠ .rsp := fun e ↦ by
  have := hC.callee r hr
  rw [e] at this
  simp [Open.callee] at this

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

omit [Host] in
theorem noSlot {q : BitVec 64} : ¬ (C.wait p m).Slot q := fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in `pR`; `J` its states before the call. -/
theorem quiet (hC : C.Ok code) (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (C.wait p m).Ok) (hret : retOf m = Host.addrOf (k + C.ret))
    (hkn : ∀ x ∈ C.kn, m.regs.get64 x.1 = BitVec.ofNat 64 x.2) :
    QuietWait Host.exe p (C.wait p m).Slot m J (Host.addrOf (k + C.ret + C.over)) (Quiet.Inv (C.wait p m) (k + C.ret) (C.table code)) := by
  exact Quiet.quietWait_of (K := C.wait p m) (o := C.over) (kn := C.kn) (Quiet.Frag.of_placed hp C.ret C.len) hK hJ (fun r n h ↦ hkn (r, n) (mem_of_lookup h)) hret hC.wait

/-- **When the wait is over**, RSP, the pool's register and the kept ones are as the call left them. -/
theorem out (hC : C.Ok code) (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (C.wait p m) (k + C.ret) (C.table code) st)
    (hpc : st.pc = Host.addrOf (k + C.ret + C.over)) :
    rspOf st.data = rspOf m + 8#64 ∧ (∀ r ∈ C.pR :: C.keep, st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp hC.regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := C.over) (Quiet.Frag.of_placed hp C.ret C.len) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hC.last.2
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy ↦ hs.regs y (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  have h1 : st.data.regs.get64 .rsp = Quiet.Ctx.ini (C.wait p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) List.mem_cons_self
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h1
  refine ⟨h1, fun r hr ↦ ?_, hs.df⟩
  have h2 : st.data.regs.get64 r = Quiet.Ctx.ini (C.wait p m) r + BitVec.ofNat 64 0 :=
    hreg (r, .ini r 0) (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun r ↦ (r, Quiet.AV.ini r 0)) hr))
  rwa [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right (hC.ne hr)] at h2

end

section
variable [Host] {k : Nat} {c : DispCtx} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d0 : MachineData} {n Sd : Nat} {o : MachineState}

/-- **The registers at `drain`'s call**: its argument and the site's own register the pool, the kept ones as at the opening. -/
theorem view_regs (hC : C.Ok code) (thr : Nat → BitVec 64) : reg (C.view code k c Sd thr o.data) .rdi = c.X.p ∧
    rspOf (C.view code k c Sd thr o.data) = c.base + 16#64 - 8#64 ∧ reg (C.view code k c Sd thr o.data) C.pR = c.X.p ∧
    ∀ r ∈ C.keep, reg (C.view code k c Sd thr o.data) r = reg o.data r := by
  have hvr := Open.viewRegs_get (K := C.ctx c Sd thr o.data) (fin := C.fin code) o.data.regs
  refine ⟨hvr.1, hvr.2.1, ?_, fun r hr ↦ ?_⟩
  · refine (hvr.2.2 C.pR (hC.callee _ List.mem_cons_self)).trans ?_
    unfold Open.Ctx.regV
    rw [hC.pool]
    rfl
  · refine (hvr.2.2 r (hC.callee _ (List.mem_cons_of_mem _ hr))).trans ?_
    unfold Open.Ctx.regV
    rw [of_decide_eq_true (List.all_eq_true.mp hC.kept r hr)]
    cases r <;> rfl

/-- The registers that hold a number at `drain`'s call. -/
theorem view_known (hC : C.Ok code) (thr : Nat → BitVec 64) : ∀ x ∈ C.kn, (C.view code k c Sd thr o.data).regs.get64 x.1 = BitVec.ofNat 64 x.2 := fun x hx ↦ by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hC.known x hx)
  refine ((Open.viewRegs_get (K := C.ctx c Sd thr o.data) (fin := C.fin code) o.data.regs).2.2 x.1 (by obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h.1; exact reg_of_beq e ▸ hy)).trans ?_
  unfold Open.Ctx.regV
  rw [of_decide_eq_true h.2]
  rfl

/-- **The lock, to the store that opens the dispatch**, with the registers `kr` that its walk leaves alone (`open_step` with registers). -/
theorem open_stepK {rs : List (Reg64 × Sym)} {H : HeadCode code K rs} (hp : Placed code k) {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} {pR : Reg64} {op : Nat} {kr : List Reg64}
    (hw : run code jt cuts H.pool (lockS K.fsz) = some lv)
    (hok : leavesOk (fun lf ↦ lockCore K rs pR op lf && (openRest lf && kr.all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad lv = true)
    (hn : nOk K rs = true) (hsl : slotsOk K = true) {st : MachineState} (h : AtPool H k c n sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCore K k c pR op n sh.data st' ∧
      (∃ v, entryClosed ≤ v ∧ WordAt st'.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧ ∀ r ∈ kr, reg st'.data r = reg st.data r) st := by
  refine (lock_core (ex := fun lf ↦ openRest lf && kr.all fun r ↦ decide (lf.S.reg r = some (.reg r))) hp hh hw hok hn hsl h).2.2.mono
    fun st' ⟨hc, lf, hex, hm'⟩ ↦ ⟨hc, ?_, fun r hr ↦ ?_⟩
  · obtain ⟨v, hv, hw⟩ := (hh.inv.pool h.T2).closed
    have hex := (Bool.and_eq_true_iff.mp hex).1
    refine ⟨v, hv, hw.of_agree fun i hi ↦ ?_⟩
    have hun := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hex i (List.mem_range.mpr hi))
    have hb := hm'.mem 3 c.X.p 640 rfl (256 + i) (by omega)
    unfold memByte at hb
    rw [hun] at hb
    rw [add_add_ofNat]
    exact hb.trans (h.pool _ h.T2 ⟨h.T2, .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolBytes; omega))⟩)
  · exact hm'.regs r _ (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hex).2 r hr))

/-- **The pool's facts at the opening**, with the site's own view of `drain`'s call. -/
theorem facts (hI : HeadInv K c σc lines d0) (H : OpenPre K c σc lines d0) (hr0 : rspOf d0 = c.base + 16#64) (hT : 2 ≤ c.X.T) (hC : C.Ok code)
    (hsl : slotsOk K = true) (hdata : dataOk K = true) (hSd : Sd + drainFrame + 8 ≤ c.S) (hcore : AtCore K k c C.pR C.opn n d0 o) :
    OpenFacts K c σc lines n Sd d0 o.data (C.view code k c Sd σc.thr o.data) := by
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
  have hvr := Open.viewRegs_get (K := C.ctx c Sd σc.thr o.data) (fin := C.fin code) o.data.regs
  have hF8 : c.base + 16#64 - 8#64 = c.base + 8#64 := by bv_omega
  generalize hmv : C.view code k c Sd σc.thr o.data = m
  have hrsp : rspOf m = c.base + 8#64 := by rw [← hmv]; exact hvr.2.1.trans hF8
  have hrdi : reg m .rdi = c.X.p := by rw [← hmv]; exact hvr.1
  have hdfm : m.df = false := by
    rw [← hmv]; exact (Open.view_df (K := C.ctx c Sd σc.thr o.data) (fin := C.fin code) (ret := Host.addrOf (k + C.ret)) (d := o.data)).trans hcore.df
  have hkm : Kept o.data.dmem m.dmem := by rw [← hmv]; exact fun q hq ↦ Open.view_kept hq
  have hsm : SameOutside o.data.dmem m.dmem fun q ↦ InRange c.base 16 q ∨ InRange c.X.p 8 q ∨ InRange (c.X.p + BitVec.ofNat 64 256) 8 q := by
    rw [← hmv]
    refine fun q hq ↦ Open.viewMem_off fun hs ↦ ?_
    rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
    · exact absurd (show _ ∈ C.cert.wr from ho) (by rw [hC.own.2]; exact List.not_mem_nil)
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · have hs : InRange (c.base + 16#64 - 8#64) 8 q := hs
      rw [hF8] at hs
      refine hq (.inl ?_)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ 8 (by omega)]; omega), toNat_add_ofNat _ 8 (by omega)] at hs
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
  exact openFacts hI H hr0 hT hsl hdata hSd hcore.mem hrsp hrdi hdfm hkm hsm

/-- **The site is a dispatch** for the pool's contract, from its opening to the end of its wait, for the site's job and any stops `Stp` that a
dispatch may have. -/
theorem dispatchAt {Stp : MachineState → Prop} (hStp : StopsOk Stp) (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T) (hC : C.Ok code)
    (hp : Placed code k) (hSd : Sd + drainFrame + 8 ≤ c.S) (hbud : c.rt.budget ≤ Sd + drainFrame) (hcore : AtCore K k c C.pR C.opn n d0 o)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) (hn : CounterRoom c.X.T n 0)
    (hw0 : c.X.w0 = 0) (hcellE : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel) (hcells : CellsGot c.X.T c.X.tbs c.X.off)
    (OF : OpenFacts K c σc lines n Sd d0 o.data (C.view code k c Sd σc.thr o.data)) :
    DispatchAt c.rt Sd c.X.T c.X.tbs c.X.off (K.job c n) c.X.cell σc lines c.X.wp o (C.view code k c Sd σc.thr o.data)
      (C.wait c.X.p (C.view code k c Sd σc.thr o.data)).Slot (fun _ ↦ False) (Host.addrOf (k + C.ret + C.over)) (C.Before code k c Sd σc.thr o.data)
      (C.After code k c (C.view code k c Sd σc.thr o.data)) Stp := by
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8; have := hf.al
  have PP := hI.pool hT
  have hpn := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hwn := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
  let KO := C.ctx c Sd σc.thr o.data
  have h16 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hvr := Open.viewRegs_get (K := KO) (fin := C.fin code) o.data.regs
  have hdi : reg (C.view code k c Sd σc.thr o.data) .rdi = c.X.p := hvr.1
  have hsp : rspOf (C.view code k c Sd σc.thr o.data) = c.base + 16#64 - 8#64 := hvr.2.1
  have hret : retOf (C.view code k c Sd σc.thr o.data) = Host.addrOf (k + C.ret) := Open.view_ret
  have hpR := (view_regs (k := k) (c := c) (Sd := Sd) (o := o) hC σc.thr).2.2.1
  have hal : c.X.p.toNat % 128 = 0 := by rw [← hdi]; exact OF.there.align
  have hro : ∀ q, ¬ KO.In .own q := fun q ⟨_, ho, _⟩ ↦ by
    have ho : _ ∈ C.cert.rd ++ C.cert.wr := ho
    rw [hC.own.1, hC.own.2] at ho
    exact absurd ho List.not_mem_nil
  have hnoOwn : ∀ {x}, x ∉ KO.C.own := fun {x} ho ↦ by
    have ho : x ∈ C.cert.rd ++ C.cert.wr := ho
    rw [hC.own.1, hC.own.2] at ho
    exact absurd ho List.not_mem_nil
  have hroom : Sd + drainFrame + 8 ≤ (c.base + 16#64).toNat := by rw [h16]; omega
  have hK : KO.Ok := Open.ctx_ok_of (K := KO) OF.rtO OF.there hdi hsp rfl rfl PP.workers (fun q hq ↦ (OF.loc q hq).2) hroom
    (fun _ ho ↦ absurd ho hnoOwn) (fun _ ho ↦ absurd ho hnoOwn) fun q hq ↦ absurd hq (hro q)
  have hTb : 24 * c.X.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hwn; omega
  have hMem : Open.Mem KO o.data.dmem :=
    Open.mem_of OF.rtO OF.live rfl hTb OF.array.1 OF.array.2 (fun q hq ↦ absurd hq (hro q)) OF.stk OF.top
  have hgen : Open.Bytes o.data.dmem c.X.p 8 KO.g0 := by
    have hw : WordAt o.data.dmem c.X.p 8 (wordOf o.data.dmem c.X.p 8) := ⟨fun i hi ↦ hMem.map .pool _ (inRange_ofNat (n := 640) (by omega) (by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt C.pR [] C.cert) o.data :=
    Open.sat_open (K := KO) (pR := C.pR) (ps := []) hMem hcore.rsp hcore.pool rfl hgen
      (fun _ ho ↦ absurd (show _ ∈ C.cert.rd from ho) (by rw [hC.own.1]; exact List.not_mem_nil)) (fun _ ho ↦ absurd ho List.not_mem_nil) hcore.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  have hF16 : KO.F.toNat % 16 = 0 := by show (c.base + 16#64).toNat % 16 = 0; rw [h16]; omega
  have hopen := Open.quietOpen_view (K := KO) (σ := σc) (slot := (C.wait c.X.p (C.view code k c Sd σc.thr o.data)).Slot) (priv := fun _ ↦ False) hfrag hK
    hC.check hC.fixed hcore.pc hSat rfl rfl hbud hal hF16
    (fun q ⟨_, ho, _⟩ ↦ absurd (show _ ∈ C.cert.rd from ho) (by rw [hC.own.1]; exact List.not_mem_nil))
    (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd (show _ ∈ C.cert.wr from ho) (by rw [hC.own.2]; exact List.not_mem_nil)⟩) hshut
  have hKok : (C.wait c.X.p (C.view code k c Sd σc.thr o.data)).Ok := ⟨hpR, hC.ne List.mem_cons_self, by
    show c.X.p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpn
    unfold poolExited
    omega, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  exact {
    pre := by have := OF.pre; rwa [hw0] at this
    cellEq := hcellE
    rtAt := OF.rtV
    tls := OF.tls
    cells := hcells
    loc := fun q hq ↦ (OF.loc q hq).1
    there := OF.there
    room := hn
    entry0 := by rw [hdi]; exact (Open.view_entry hK).wordAt (by decide)
    exited0 := by rw [hdi]; exact OF.memV.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hdi]
      exact quiet hC hp (Open.saved_of (K := KO.seen (C.fin code) (Host.addrOf (k + C.ret)) o.data) (by
        show (reg (C.view code k c Sd σc.thr o.data) .rdi).toNat % 128 = 0
        rw [hdi]; exact hal) hvr.1 hvr.2.1) hKok hret (view_known hC σc.thr)
    stops := hStp
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (noSlot h).elim) False.elim
    pool := fun stk mem ↦ OF.bar _ (fun _ ↦ noSlot) Stp stk mem }

end

end SiteCert

#guard_axioms SiteCert.facts
#guard_axioms SiteCert.dispatchAt
#guard_axioms SiteCert.out
#guard_axioms SiteCert.open_stepK

end

end ProverX64V3Clmul.DispKit
