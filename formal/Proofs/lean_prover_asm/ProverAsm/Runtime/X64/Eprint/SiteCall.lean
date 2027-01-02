module

public import ProverAsm.Runtime.X64.Eprint.Site
public import ProverAsm.Runtime.X64.Eprint.Ends
import ProverAsm.Runtime.X64.Hrk.Steps
import ProverAsm.Heavy

/-!
# A walk that builds a message in the caller's frame and calls `__eprint`

A caller of `__eprint` (`Site.lean`) writes the message's arguments to its frame, `a` bytes from RSP on, two words for each argument: the address of its value
and its function. A walk from a state of the caller to the call (`msgLeaf` checks its leaf) gives `EprintPre`.

- `ConstAt`: a constant of the image (the template), the bytes that neither the caller nor `__eprint` writes.
- `FrameRead`: a byte of an argument's value, off the caller's frame, or on it and not among the message's own words.
- **`site_call`**: from `Site` and the message's bytes, the walk reaches the entry of `__eprint` in `EprintPre`, with the return into the caller after the call.
- `site_message`, `site_ends`: the run of `__eprint` from there to its return (`EprintPost`), or its stop after a failed `write`; in one given execution
  with all ends named.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom Trace CallThen)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- **A constant of the image**: the bytes `bs` at `c`, which neither the caller's frame nor `__eprint` writes. -/
structure ConstAt [Host] (σ : RtState) (S L : Nat) (tb : BitVec 64) (m : MachineData) (c : BitVec 64) (bs : List UInt8) : Prop where
  bytes : BytesAt m.dmem c bs
  room : NoWrap c bs.length
  read : ∀ i < bs.length, SiteRead σ S L tb m (c + BitVec.ofNat 64 i)

/-- **A byte that an argument's value may have**, for a message whose `n` arguments' words are at `a` from RSP: off the frame and read only, or on the
frame and not one of those words. -/
def FrameRead [Kraken.Labels] (σ : RtState) (S L : Nat) (tb : BitVec 64) (m : MachineData) (a n : Nat) (p : BitVec 64) : Prop :=
  SiteRead σ S L tb m p ∨ (InRange (rspOf m) L p ∧ ¬ InRange (rspOf m + BitVec.ofNat 64 a) (16 * n) p)

/-- **The leaf of a walk that builds a message**: RSP is the entry's, RDI is the template's label, RSI is the arguments' words `a` bytes from RSP, and
for each argument `j` they are its value `v` and its function's label `f`; nothing else is written but the return address and these words. -/
def msgLeaf (S1 : SState) (tpl : Label) (a : Nat) (ws : List (Sym × Label)) : Bool :=
  decide (S1.reg .rsp = some (.ptr 0 0)) && decide (S1.reg .rdi = some (.label tpl)) && decide (S1.reg .rsi = some (.ptr 0 (8 + a))) &&
    (List.range ws.length).all (fun j ↦ match ws[j]? with
      | some (v, f) => (List.range 8).all fun i ↦ decide (findWrite 0 (8 + a + 16 * j + i) S1.mem = some (v, i)) &&
          decide (findWrite 0 (8 + a + 16 * j + 8 + i) S1.mem = some (.label f, i))
      | none => true) &&
    writesWithin S1 [(0, 0, 8), (0, 8 + a, 8 + a + 16 * ws.length)]

/-- **A call of `__eprint` that entered with the return `ret` and RSP `r0` is over**: `__eprint` has returned as `EprintPost` says, or it is at the stop after a
failed `write` that a run from its entry to it makes. -/
def CallBack [Host] (rt : Runtime) (S : Nat) (σ : RtState) (tb e : BitVec 64) (ret : Int64) (r0 : BitVec 64) (st' : MachineState) : Prop :=
  (∃ m1, retOf m1 = ret ∧ rspOf m1 = r0 ∧ BackFrom m1 st' ∧ EprintPost rt S σ tb m1 st'.data) ∨
    ∃ m1, AtStderrCause e ⟨m1, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ st'

/-- **The same in the execution `t`**, which enters `__eprint` at its place `q` from `p` on, with the return `ret` and RSP `r0`: it returns, or it is at the
stop after a `write` that it made and that failed, or a call of `write` has no return, or `EINTR` comes for ever. -/
def CallEnds [Host] (rt : Runtime) (S : Nat) (σ : RtState) (tb e : BitVec 64) (t : Nat → MachineState) (p : Nat) (ret : Int64) (r0 : BitVec 64) : Prop :=
  ∃ q, p ≤ q ∧ retOf (t q).data = ret ∧ rspOf (t q).data = r0 ∧ (t q).pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧
    ((∃ j, q < j ∧ BackFrom (t q).data (t j) ∧ EprintPost rt S σ tb (t q).data (t j).data) ∨ (∃ j, StderrAt t q e j) ∨ ∃ i, q ≤ i ∧ EprintStuck t e i)

/-- The environment of a walk from a caller's state: its frame is the return address and the `L` bytes from RSP on. -/
def siteEnv [Kraken.Labels] (m : MachineData) (L : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(rspOf m - 8#64, L + 8)] (fun _ ↦ 0) ret

end

public section

variable [Host] {rt : Runtime} {S L k i j a : Nat} {σ : RtState} {tb : BitVec 64} {st : MachineState} {code : List Directive} {jt : List (Nat × Nat)}
  {S1 : SState} {tpl : Label} {ps : List FmtPiece} {xs : List Arg} {ws : List (Sym × Label)}

omit [Host] in
/-- A pointer of the walk's frame: the caller's RSP and `o` bytes. -/
theorem eval_ptr [Host] (m : MachineData) (L : Nat) (ret : BitVec 64) (o : Nat) : (Sym.ptr 0 (8 + o)).eval (siteEnv m L ret) = rspOf m + BitVec.ofNat 64 o := by
  show rspOf m - 8#64 + BitVec.ofNat 64 (8 + o) = _
  rw [← addr_add, show rspOf m - 8#64 + BitVec.ofNat 64 8 = rspOf m from BitVec.sub_add_cancel _ _]

omit [Host] in
theorem msgLeaf_words (h : msgLeaf S1 tpl a ws = true) {j : Nat} {v : Sym} {f : Label} (hj : ws[j]? = some (v, f)) :
    (∀ i < 8, findWrite 0 (8 + a + 16 * j + i) S1.mem = some (v, i)) ∧ ∀ i < 8, findWrite 0 (8 + a + 16 * j + 8 + i) S1.mem = some (.label f, i) := by
  simp only [msgLeaf, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.2 j (List.getElem?_eq_some_iff.mp hj).1
  rw [hj] at this
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨fun i hi ↦ (this i hi).1, fun i hi ↦ (this i hi).2⟩

/-- **The call of `__eprint` from a walk**: from `Site` for a frame of `L` bytes, the template's bytes and the arguments' values, the walk reaches the entry of
`__eprint` in `EprintPre`. `ws` are the walk's words for the arguments `xs`. -/
theorem site_call (hp : NativeRustcX64.Placed code k)
    (hw : run code jt [] i (init [L + 8] [(.rsp, .ptr 0 8)]) = some [⟨[], S1, .call ProverX64V3Clmul.Runtime.StdioEprint.entryLabel j⟩])
    (hpc : st.pc = Host.addrOf (k + i)) (h : Site rt S σ tb L st.data) (hl : a + 16 * ws.length ≤ L) (hn : xs.length = ws.length)
    (hS1 : msgLeaf S1 tpl a ws = true)
    (hv : ∀ (jj : Nat) (v : Sym) (f : Label) (x : Arg), ws[jj]? = some (v, f) → xs[jj]? = some x →
      x.val = v.eval (siteEnv st.data L (Host.addrOf (k + j)).toBitVec) ∧ x.fn = f)
    (hT : ConstAt σ S L tb st.data (addrOf tpl) (fmtTemplate ps))
    (hI : ∀ x ∈ xs, x.Is st.data.dmem ∧ ∀ p, x.foot p → FrameRead σ S L tb st.data a xs.length p) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + j) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl) (rspOf st.data + BitVec.ofNat 64 a) ps xs) st1.data) st := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have h3 := h.room
  have hal := h.align
  unfold NoWrap at h3
  have hf : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  let env : Env := siteEnv st.data L (Host.addrOf (k + j)).toBitVec
  have hin : ∀ i < L + 8, SiteW L st.data (rspOf st.data - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold SiteW
    rw [toNat_add_of_lt (by omega)]
    omega
  have hwf : env.WFRo := wfRo_split [(rspOf st.data - 8#64, L + 8)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨fun i hi ↦ (h.wr (hin i hi)).1, by show (rspOf st.data - 8#64).toNat + (L + 8) ≤ 2 ^ 64; omega⟩) (List.pairwise_singleton _ _) nofun
  have hm : Match env (init [L + 8] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf st.data = rspOf st.data - 8#64 + 8#64
    rw [BitVec.sub_add_cancel], trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  refine walk_run hp hw hwf (rets_ok (j := j) (by simp [rets]) rfl) hpc hm [(0, 0, 8), (0, 8 + a, 8 + a + 16 * ws.length)] (fun lf hlf ↦ ?_)
    fun lf hlf st1 g hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · simp only [msgLeaf, Bool.and_eq_true] at hS1
    exact hS1.2
  have hS1' := hS1
  simp only [msgLeaf, Bool.and_eq_true, decide_eq_true_eq] at hS1
  obtain ⟨⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, -⟩, -⟩ := hS1
  have hs' : SameOutside st.data.dmem st1.data.dmem (SiteW L st.data) := hs.mono fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (cases hb; unfold SiteW; simp only at h4 h5; omega)
  -- what the walk writes: the return address and the arguments' words
  have hsW : SameOutside st.data.dmem st1.data.dmem fun p ↦ ((rspOf st.data).toNat - 8 ≤ p.toNat ∧ p.toNat < (rspOf st.data).toNat) ∨
      ((rspOf st.data).toNat + a ≤ p.toNat ∧ p.toNat < (rspOf st.data).toNat + a + 16 * ws.length) :=
    hs.mono fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> (cases hb; simp only at h4 h5; omega)
  have rdb : ∀ {p : BitVec 64}, SiteRead σ S L tb st.data p → st1.data.dmem.get? p = st.data.dmem.get? p := fun hp ↦ hs' _ (hp.1.not_wr h)
  have hct : BytesAt st1.data.dmem (addrOf tpl) (fmtTemplate ps) := fun i hi ↦ (rdb (hT.read i hi)).trans (hT.bytes i hi)
  have ea : ∀ o : Nat, rspOf st.data - 8#64 + BitVec.ofNat 64 (8 + o) = rspOf st.data + BitVec.ofNat 64 o := fun o ↦ by
    rw [← addr_add, show rspOf st.data - 8#64 + BitVec.ofNat 64 8 = rspOf st.data from BitVec.sub_add_cancel _ _]
  have hnw : ∀ {o n : Nat}, o + n ≤ L → 0 < n → NoWrap (rspOf st.data + BitVec.ofNat 64 o) n := fun {o n} ho hn ↦ by
    unfold NoWrap
    rw [toNat_add_of_lt (by omega)]
    omega
  have hsub : ∀ {o n : Nat} {p : BitVec 64}, o + n ≤ L → InRange (rspOf st.data + BitVec.ofNat 64 o) n p → InRange (rspOf st.data) L p := fun ho hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    rw [addr_add]
    exact inRange_at h.room (by omega)
  have wr : ∀ (o : Nat) (v : Sym), o + 8 ≤ L + 8 → (∀ i < 8, findWrite 0 (o + i) S1.mem = some (v, i)) →
      WordAt st1.data.dmem (rspOf st.data - 8#64 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun o v ho hw ↦
    word_written g.1 (r := 0) (o := o) (n := 8) (b := rspOf st.data - 8#64) (sz := L + 8) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have ae : ∀ jj : Nat, argAt (rspOf st.data + BitVec.ofNat 64 a) jj = rspOf st.data - 8#64 + BitVec.ofNat 64 (8 + a + 16 * jj) := fun jj ↦ by
    rw [show 8 + a + 16 * jj = 8 + (a + 16 * jj) by omega, ea, argAt, addr_add]
  have hMis : (message (addrOf tpl) (rspOf st.data + BitVec.ofNat 64 a) ps xs).Is st1.data.dmem := by
    refine ⟨hct, hT.room, fun jj x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hjj : jj < ws.length := hn ▸ (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨⟨v, f⟩, hwj⟩ : ∃ w, ws[jj]? = some w := ⟨ws[jj], List.getElem?_eq_getElem hjj⟩
      obtain ⟨e1, e2⟩ := hv jj v f x hwj hx
      obtain ⟨w1, w2⟩ := msgLeaf_words hS1' hwj
      have hjl : a + 16 * jj + 16 ≤ L := by have := hn ▸ (List.getElem?_eq_some_iff.mp hx).1; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [ae, e1]
        exact wr _ v (by omega) w1
      · rw [ae, show rspOf st.data - 8#64 + BitVec.ofNat 64 (8 + a + 16 * jj) + 8#64 = _ from addr_add _ _ _, show 8 + a + 16 * jj + 8 = 8 + a + 16 * jj + 8 from rfl, e2]
        exact wr _ (.label f) (by omega) w2
      · rw [show argAt (rspOf st.data + BitVec.ofNat 64 a) jj = rspOf st.data + BitVec.ofNat 64 (a + 16 * jj) from addr_add _ _ _]
        exact hnw (by omega) (by omega)
    · refine x.frame _ _ (hI x hx).1 fun p hp ↦ ?_
      rcases (hI x hx).2 p hp with hp | ⟨hp1, hp2⟩
      · exact rdb hp
      · refine hsW p fun hw ↦ ?_
        have h3' := h.room
        unfold NoWrap at h3'
        rw [Sym.inRange_iff (by omega)] at hp1
        rw [Sym.inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega)] at hp2
        omega
  refine .done _ ⟨g.2.2.1, g.2.2.2, (g.1.regs .rsp _ hrsp).trans (BitVec.add_zero _), h.eprintPre ((g.1.regs .rsp _ hrsp).trans (BitVec.add_zero _))
    (g.1.df.trans h.df) (g.1.regs .rdi _ hrdi) ((g.1.regs .rsi _ hrsi).trans (ea a)) hk hs' hMis fun p hp ↦ ?_⟩
  rcases hp with hp | ⟨jj, hjj, hp⟩ | ⟨x, hx, hp⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact .inl (hT.read i hi)
  · exact .inr (hsub (o := a + 16 * jj) (n := 16) (by omega) (by rw [← addr_add]; exact hp))
  · rcases (hI x hx).2 p hp with hp | hp
    · exact .inl hp
    · exact .inr hp.1

omit [Host] in
theorem forall₂_get {R : Sym × Label → Arg → Prop} : ∀ {ws : List (Sym × Label)} {xs : List Arg}, List.Forall₂ R ws xs →
    ∀ (jj : Nat) (w : Sym × Label) (x : Arg), ws[jj]? = some w → xs[jj]? = some x → R w x
  | _, _, .cons h _, 0, w, x, hw, hx => by
    obtain rfl := Option.some.inj hw
    obtain rfl := Option.some.inj hx
    exact h
  | _, _, .cons _ t, jj + 1, w, x, hw, hx => forall₂_get t jj w x hw hx

/-- **`site_call`, with the arguments as a list**: `ws` and `xs` correspond one to one. -/
theorem site_call' (hp : NativeRustcX64.Placed code k)
    (hw : run code jt [] i (init [L + 8] [(.rsp, .ptr 0 8)]) = some [⟨[], S1, .call ProverX64V3Clmul.Runtime.StdioEprint.entryLabel j⟩])
    (hpc : st.pc = Host.addrOf (k + i)) (h : Site rt S σ tb L st.data) (hl : a + 16 * ws.length ≤ L)
    (hS1 : msgLeaf S1 tpl a ws = true)
    (hv : List.Forall₂ (fun (w : Sym × Label) (x : Arg) ↦ x.val = w.1.eval (siteEnv st.data L (Host.addrOf (k + j)).toBitVec) ∧ x.fn = w.2) ws xs)
    (hT : ConstAt σ S L tb st.data (addrOf tpl) (fmtTemplate ps))
    (hI : ∀ x ∈ xs, x.Is st.data.dmem ∧ ∀ p, x.foot p → FrameRead σ S L tb st.data a xs.length p) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + j) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl) (rspOf st.data + BitVec.ofNat 64 a) ps xs) st1.data) st :=
  site_call hp hw hpc h hl hv.length_eq.symm hS1 (fun jj v f x hw hx ↦ forall₂_get hv jj (v, f) x hw hx) hT hI

/-- **What a call of `__eprint` takes of the library**, with `S` bytes of stack for it: `__eprint` and `core::fmt::write` take `112` each, `S0` and `Sa` are what
the callees of each may use, `S1` what a call of the C library may use. The code of `__eprint` and of the writer, `__tls_get_addr`, and the contracts of `write`
and `__errno_location` for the calls `Cm` and the results `U` that ask again. -/
structure EprintEnv (rt : Runtime) (Cm : Hrk.CallRel) (U : AskRel) (S S0 S1 Sa : Nat) (tb e : BitVec 64) (ke kf ks ka ki : Nat) : Prop where
  stack : 112 + S0 ≤ S
  stack0 : 112 + Sa ≤ S0
  stack1 : 112 + S1 ≤ Sa
  eprint : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StdioEprint.code ke
  writer : WriterCode kf ks ka ki
  tls : TlsGetAddrSpec rt S0 tb
  plt : PltJmp "__tls_get_addr"
  calls : WriteCalls rt Cm U S1 e

omit [Host] in
/-- The message's arguments are at an even address, and its pieces have an argument for each place. -/
theorem Site.shape [Host] {m : MachineData} (h : Site rt S σ tb L m) (ha : a % 2 = 0) (hl : a < L) (hps : ∀ p ∈ ps, p.ok = true)
    (hc : fmtArgCount ps ≤ xs.length) : Shape (rspOf m + BitVec.ofNat 64 a) ps xs := by
  have h2 := h.room
  unfold NoWrap at h2
  have := h.align
  exact ⟨hps, hc, by rw [toNat_add_of_lt (by omega)]; omega⟩

/-- **The message of a call of `__eprint`**: from the entry in `EprintPre` (`site_call`), the run comes back to the caller after `__eprint` returns as
`EprintPost` says, or it is at the stop after a failed `write` that a run from the entry to it makes. -/
theorem site_message {R : Retries rt} {S0 S1 Sa ke kf ks ka ki : Nat} {e T A r0 : BitVec 64} {ret : Int64} {ps : List FmtPiece} {xs : List Arg}
    (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (hM : Shape A ps xs) (hxs : ∀ x ∈ xs, ArgOk rt Comes R.Lowers R.Left Sa e x)
    (hpre : Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = ret ∧
      rspOf st1.data = r0 ∧ EprintPre rt S σ tb (message T A ps xs) st1.data) st) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e ret r0) st := by
  refine hpre.bind fun ⟨m1, pc⟩ ⟨h1, h2, h3, E⟩ ↦ ?_
  obtain rfl : pc = _ := h1
  exact (eprint_message K.stack K.stack0 K.stack1 K.eprint K.writer K.tls K.plt K.calls hM hxs E).mono fun r h4 ↦
    h4.elim (fun h5 ↦ .inl ⟨m1, h2, h3, h5⟩) fun h5 ↦ .inr ⟨m1, h5⟩

/-- **The same in one given execution**, from its place `p`: it returns from `__eprint`, or it is at the stop after a `write` that it made and that failed,
or a call of `write` has no return, or `EINTR` comes for ever. -/
theorem site_ends {t : Nat → MachineState} {p S0 S1 Sa ke kf ks ka ki : Nat} {e T A r0 : BitVec 64} {ret : Int64} {ps : List FmtPiece} {xs : List Arg}
    (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (K : EprintEnv rt (CallThen t) (fun _ _ _ _ ↦ True) S S0 S1 Sa tb e ke kf ks ka ki) (hM : Shape A ps xs)
    (hxs : ∀ x ∈ xs, ArgOk rt (CallThen t) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) Sa e x)
    (hpre : Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = ret ∧
      rspOf st1.data = r0 ∧ EprintPre rt S σ tb (message T A ps xs) st1.data) (t p)) :
    CallEnds rt S σ tb e t p ret r0 := by
  obtain ⟨q, h0, h1, h2, h3, E⟩ := hpre.along_trace ht hbase rfl
  refine ⟨q, h0, h2, h3, h1, ?_⟩
  have hq : t q = ⟨(t q).data, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ := congrArg (fun x ↦ (⟨(t q).data, x⟩ : MachineState)) h1
  rcases eprint_ends ht hbase K.stack K.stack0 K.stack1 K.eprint K.writer K.tls K.plt K.calls hM hxs E hq with ⟨j, h4, h5, h6⟩ | ⟨j, h4⟩ | ⟨i, h4, h5⟩
  · exact .inl ⟨j, h4, h5, h6⟩
  · exact .inr (.inl ⟨j, h4⟩)
  · exact .inr (.inr ⟨i, h4, h5⟩)

end

#guard_axioms site_call
#guard_axioms site_call'
#guard_axioms Site.shape
#guard_axioms site_message
#guard_axioms site_ends

end ProverAsm.Runtime.Eprint
