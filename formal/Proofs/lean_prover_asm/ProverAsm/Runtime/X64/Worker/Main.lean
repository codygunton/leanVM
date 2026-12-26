module

public import ProverAsm.Runtime.X64.Worker.Once
public meta import ProverAsm.Runtime.X64.Worker.Frm
public import ProverAsm.Runtime.X64.Worker.Atoms
public meta import ProverAsm.Runtime.X64.Worker.Atoms
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
import all Kraken.X64.Semantics

/-!
# The worker's body, up to its first wait

The body (at `233734` of the pinned assembly) sets `WORKER_ID` and `IN_TASK`, takes a reference to its own `Thread` and
publishes it as its handle in its entry of the pool's array (`Once`). `main_run` ends before the first load of the
pool's generation (directive `51`).

Regions: `0` the frame, 128 bytes; `1` `WORKER_ID`; `2` `IN_TASK`; `3` `CURRENT`; `4` the entry; read only, `5` the
pool's array (its address and length, at `576`), `6` and `7` the GOT slots of `syscall` and `__errno_location`.
-/

namespace ProverAsm.Runtime.Worker.Main

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code jumpTargets)

@[expose] public section

/-- A cell of the thread's block (`var 0`). -/
def cell (l : Label) : Sym := .bin .add .W64 (.var 0) (.label l)

/-- The three cells. -/
def cells : List (Sym × Nat × Int) :=
  [(cell workerIdDtpoffLabel, 1, 0), (cell inTaskDtpoffLabel, 2, 0), (cell currentDtpoffLabel, 3, 0)]

def M0 : SState := cutS [136] [(.rsp, .ptr 0 128)] [] [] [5, 6, 7] []
def M12 : SState :=
  cutS [136, 8, 1, 8, 12, 16] [(.rsp, .ptr 0 8), (.rax, .var 0), (.r14, .ptr 5 (-576))] [] cells [5, 6, 7] []
def M28 : SState := cutS [136, 8, 1, 8, 12] [(.rsp, .ptr 0 8), (.r13, .ptr 4 0)] [] [] [5, 6, 7] [⟨4, 8, 4, .lit 3⟩]
def M251 : SState :=
  cutS [136, 8, 1, 8, 12, 16, 8, 8] [(.rsp, .ptr 0 8)]
    [(gotLabel "syscall", 6), (gotLabel "__errno_location", 7)] [] [5, 6, 7] [⟨0, 32, 8, .lit 0⟩]

/-- The address and the width of the word that directive `i` loads. -/
def loadAddr (code : List Directive) (i : Nat) (S : SState) : Option (Sym × Nat) :=
  match code[i]? with
  | some (.instr (.regular .W64 w (.mov (.reg _) (.regOrMem (.mem a))))) => (S.addr a).map fun x ↦ (x, w.bytes)
  | _ => none

/-- Entry `i` of the array at `arr`. -/
def entryAt (arr i : BitVec 64) : BitVec 64 := arr + i * 24#64

/-- The body's own ranges: the three cells, and the entry `e` up to its `Once` word. -/
def own [Kraken.Labels] (tb e : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tb + addrOf workerIdDtpoffLabel, 8), (tb + addrOf inTaskDtpoffLabel, 1), (tb + addrOf currentDtpoffLabel, 8),
    (e, 12)]

/-- **The registers and the words of the frame at the first load of the pool's generation** (directive `51`), where the
wait loop begins; the body was entered at `m0`. RBX and RBP hold what the GOT slots of `syscall` and `__errno_location`
held at the thread's creation. -/
structure AtLoop [Host] (k : Nat) (m0 : MachineData) (tb pool i : BitVec 64) (d1 : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 51)
  rsp : rspOf st.data = frameOf m0 128 + BitVec.ofNat 64 8
  r14 : reg st.data .r14 = pool
  r15 : reg st.data .r15 = frameOf m0 128 + 40#64
  r13 : reg st.data .r13 = 0#64
  rbx : ∀ v : BitVec 64, WordAt d1 (gotAddr "syscall") 8 v.toNat → reg st.data .rbx = v
  rbp : ∀ v : BitVec 64, WordAt d1 (gotAddr "__errno_location") 8 v.toNat → reg st.data .rbp = v
  w16 : WordAt st.data.dmem (frameOf m0 128 + BitVec.ofNat 64 16) 8 i.toNat
  w24 : WordAt st.data.dmem (frameOf m0 128 + BitVec.ofNat 64 24) 8 (tb + addrOf currentDtpoffLabel).toNat
  w64 : WordAt st.data.dmem (frameOf m0 128 + BitVec.ofNat 64 64) 8 (i * 3#64).toNat

/-- The body's read-only ranges. -/
def reads [Kraken.Labels] (pool : BitVec 64) : List (BitVec 64 × Nat) :=
  [(pool + 576#64, 16), (gotAddr "syscall", 8), (gotAddr "__errno_location", 8)]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [] 0 M0
sym_walk w12 := run code jumpTargets [27, 240, 252] 12 M12
sym_walk w28 := run code jumpTargets [283] 28 M28
sym_walk w251 := run code jumpTargets [51] 251 M251

public section

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem mul64 : (Sym.bin .mul .W64 a b).eval env = a.eval env * b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ult64 : (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rfl

theorem or_eval {c d : SBool} : (SBool.or c d).eval env = (c.eval env || d.eval env) := by simp only [SBool.eval]

theorem cell_eval {l : Label} {tb : BitVec 64} (h : env.vars 0 = tb) : (cell l).eval env = tb + addrOf l := by
  show (Sym.bin .add .W64 (.var 0) (.label l)).eval env = _
  rw [add64]
  show env.vars 0 + _ = _
  rw [h]
  rfl

end

/-- **A load, as an atomic access**: of the word at its operand's address. -/
theorem atomic_load [Host] {code : List Directive} {k i n : Nat} {S : SState} {x : Sym} {env : Env} {st : MachineState}
    (hp : NativeRustcX64.Placed code k) (h : loadAddr code i S = some (x, n)) (hm : Match env S st.data)
    (hpc : st.pc = Host.addrOf (k + i)) : AtomicAt Host.exe [(x.eval env, n)] st := by
  unfold loadAddr at h
  split at h
  · rename_i w r a hi
    obtain ⟨x', hx, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hd : Host.prog[k + i]? = some (.instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem a))))) :=
      hp.1.getElem?_of hi rfl
    refine ⟨k + i, _, _, by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hpc.symm, _,
      List.mem_singleton_self _, ?_⟩
    exact ⟨rfl, hm.addr hx _⟩
  · cases h

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0' M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K K' : X → DataMem → Prop} {c : OneThread X}
  {B k ki kc nT : Nat} {tb pool arr i t : BitVec 64} {Post : OneThread X → Prop}

omit [Host] in
/-- The entry's address, as the code computes it. -/
theorem entry_addr : arr + (i + i * 2#64) * 8#64 = entryAt arr i := by
  unfold entryAt
  bv_omega

/-- **The body**, called with the pool in RDI and the worker's number `i` in RSI: at its first load of the pool's
generation, `WORKER_ID` is `i`, `IN_TASK` is `1`, the entry holds the handle `t` and its `Once` word is `0`; the
count of `t` is one higher (`K'`). -/
theorem main_run (hs : Setting rt Pk H I M0') (hK : Stable H J K) (hK' : Stable H J K')
    (h : Ok rt Pk H I M0' σ1 d1 M K c)
    (hp : NativeRustcX64.Placed code k) (hpI : NativeRustcX64.Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hpC : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.OnceThreadHandle.code kc) (hTB : rt.budget ≤ B) (hB : 168 ≤ B)
    (hk : Stk M c.st.data (128 + B))
    (hR : Ranges H M c.st.data (128 + B) (own tb (entryAt arr i)) (reads pool))
    (hpc : c.st.pc = Host.addrOf (k + 0)) (hdi : reg c.st.data .rdi = pool) (hsi : reg c.st.data .rsi = i)
    -- The tables that the code reads.
    (hti : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → H.ro q) (htn : NoWrap (addrOf workerIdTlsIndexLabel) 16)
    (ht0 : WordAt d1 (addrOf workerIdTlsIndexLabel + 8#64) 8 0)
    (hvr : ∀ i < 8, H.ro (addrOf handleVtableLabel + 32#64 + BitVec.ofNat 64 i))
    (hvw : NoWrap (addrOf handleVtableLabel + 32#64) 8)
    (hvt : WordAt d1 (addrOf handleVtableLabel + 32#64) 8 (Kraken.label! handleClosureLabel).toBitVec.toNat)
    -- The pool's array, the entry and the thread.
    (harr : WordAt d1 (pool + 576#64) 8 arr.toNat) (hlen : WordAt d1 (pool + 576#64 + BitVec.ofNat 64 8) 8 nT)
    (hlt : i.toNat < nT) (hnT : nT < 2 ^ 64)
    (honce : WordAt c.st.data.dmem (entryAt arr i + BitVec.ofNat 64 8) 4 3)
    (hcur : WordAt c.st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat) (ht : t ≠ 0#64)
    (htw : t.toNat + 16 < 2 ^ 64)
    -- The count.
    (hal : t.toNat % 8 = 0) (haA : ∀ q, InRange t 8 q → H.atom q) (hg : ∀ q, InRange t 8 q → GotApart q 1)
    (hn : ∀ x d, K x d → ∃ n, WordAt d t 8 n ∧ n < 2 ^ 62)
    (hput : ∀ x d d' n, K x d → WordAt d t 8 n → WordAt d' t 8 (n + 1) → SameOutside d d' (InRange t 8) → K' x d')
    (hgu : ∀ d d', SameOutside d d' (InRange t 8) → H.guar d d')
    (cont : ∀ c', Ok rt Pk H I M0' σ1 d1 M K' c' → AtomicAt Host.exe [(pool, 8)] c'.st →
      WordAt c'.st.data.dmem (tb + addrOf workerIdDtpoffLabel) 8 i.toNat →
      WordAt c'.st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1 →
      WordAt c'.st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat →
      WordAt c'.st.data.dmem (entryAt arr i) 8 t.toNat →
      WordAt c'.st.data.dmem (entryAt arr i + BitVec.ofNat 64 8) 4 0 →
      (∀ q, M q → ¬ scratch c.st.data (128 + B) q → ¬ InWords (own tb (entryAt arr i)) q →
        c'.st.data.dmem.get? q = c.st.data.dmem.get? q) → AtLoop k c.st.data tb pool i d1 c'.st →
      Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have hf := frame_toNat hk
  generalize he : entryAt arr i = e at *
  have m1 : (tb + addrOf workerIdDtpoffLabel, 8) ∈ own tb e := by simp [own]
  have m2 : (tb + addrOf inTaskDtpoffLabel, 1) ∈ own tb e := by simp [own]
  have m3 : (tb + addrOf currentDtpoffLabel, 8) ∈ own tb e := by simp [own]
  have m4 : (e, 12) ∈ own tb e := by simp [own]
  have hro : ∀ c' : OneThread X, ∀ K1, Ok rt Pk H I M0' σ1 d1 M K1 c' → ∀ r ∈ reads pool, ∀ (o n v : Nat), o + n ≤ r.2 →
      WordAt d1 (r.1 + BitVec.ofNat 64 o) n v → WordAt c'.st.data.dmem (r.1 + BitVec.ofNat 64 o) n v :=
    fun c' K1 h' r hr o n v ho hw ↦ hw.of_agree fun j hj ↦ h'.ro _ (by
      rw [addr_add]
      exact hR.ro r hr _ (by omega))
  -- To the call of `__tls_get_addr`.
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 12) w0 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, trivial⟩ ⟨frame_top.symm, trivial⟩ trivial trivial trivial trivial)
    fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hwf := body_wf (vars := fun _ ↦ tb) (ret := (Host.addrOf (k + 12)).toBitVec) hs h hk hR
  have hF : Frm M 128 B (own tb e) [] c.st.data 0 c1.st.data :=
    .entry hk h hs hR hh.1 ha hv (by decide +kernel) (by decide +kernel)
  obtain ⟨hpc1, hret1⟩ := hF.callPc hk h1 ha hh.2.2
  have hk1 : Stk M c1.st.data B := by
    have := hk.call hF.rsp (by decide) (by decide)
    rwa [Nat.zero_add] at this
  have once1 := hv.word hh.1 hwf (r := 4) rfl (show 8 + 4 ≤ 12 by decide) (by decide +kernel) (by decide +kernel)
    (fun j hj ↦ hR.own _ m4 (8 + j) (show 8 + j < 12 by omega)) honce
  have cur1 := hv.word hh.1 hwf (r := 3) rfl (Nat.le_refl (0 + 8)) (by decide +kernel) (by decide +kernel)
    (fun j hj ↦ by rw [Nat.zero_add]; exact hR.own _ m3 j hj) (at0 hcur)
  refine h1.tls hs hK hTB hk1 hpc1 (ha.reg hh.1 (r := .rdi) (v := .label workerIdTlsIndexLabel) rfl) hti htn ht0
    fun c2 h2 hb hax ↦ ?_
  have hd := hb.done
  have hvs : ∀ q, InWords ([] : List (BitVec 64 × Nat)) q →
      (frameOf c.st.data 128).toNat ≤ q.toNat ∧ q.toNat < (frameOf c.st.data 128).toNat + 8 :=
    fun q ⟨r, hr, _⟩ ↦ nomatch hr
  have hF2 := hF.back hk (Nat.le_refl _) hd (lo := 8) (by decide) (by decide) (fun q hq ↦ .inr (hvs q hq))
    fun j hj ↦ frame_ws hk hR hj
  have once2 : WordAt c2.st.data.dmem (e + BitVec.ofNat 64 8) 4 3 := once1.of_agree fun j hj ↦ by
    rw [addr_add]
    exact ws_back hk hR hF.rsp (Nat.le_refl _) hd (by decide) hvs m4 (show 8 + j < 12 by omega)
  have cur2 : WordAt c2.st.data.dmem (tb + addrOf currentDtpoffLabel + BitVec.ofNat 64 0) 8 (t + 16#64).toNat :=
    cur1.of_agree fun j hj ↦ by
      rw [addr_add, Nat.zero_add]
      exact ws_back hk hR hF.rsp (Nat.le_refl _) hd (by decide) hvs m3 hj
  have hbx2 : reg c2.st.data .rbx = i :=
    (hd.saved .rbx rfl).trans ((ha.reg hh.1 (r := .rbx) (v := .reg .rsi) rfl).trans hsi)
  have h142 : reg c2.st.data .r14 = pool :=
    (hd.saved .r14 rfl).trans ((ha.reg hh.1 (r := .r14) (v := .reg .rdi) rfl).trans hdi)
  -- To the count.
  refine h2.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 0) w12 (by decide +kernel) (hd.pc.trans hret1)
    (body_match rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hF2.rsp, hax.trans (BitVec.add_zero _), h142.trans ?_,
      trivial⟩ trivial ⟨(cell_eval rfl).trans (BitVec.add_zero _).symm, (cell_eval rfl).trans (BitVec.add_zero _).symm,
        (cell_eval rfl).trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial) fun lf hlf s hh3 c3 h3 ha3 hv3 ↦ ?_
  · show pool = pool + 576#64 + BitVec.ofInt 64 (-576)
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have hwf2 := body_wf (vars := fun _ ↦ tb) (ret := (Host.addrOf (k + 0)).toBitVec) hs h2 hk hR
  have m5 : (pool + 576#64, 16) ∈ reads pool := by simp [reads]
  have larr : (Sym.load 5 0 8).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 0)).toBitVec c2.st.data) = arr :=
    load_reg rfl (hro c2 K h2 _ m5 0 8 _ (show 0 + 8 ≤ 16 by decide) (at0 harr))
  have llen : ((Sym.load 5 8 8).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 0)).toBitVec c2.st.data)).toNat = nT := by
    rw [load_eval rfl (hro c2 K h2 _ m5 8 8 _ (show 8 + 8 ≤ 16 by decide) hlen), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnT]
  have lcur : (Sym.load 3 0 8).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 0)).toBitVec c2.st.data) = t + 16#64 := load_reg rfl cur2
  have lbx : (Sym.reg .rbx).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 0)).toBitVec c2.st.data) = i := hbx2
  have hu : (t + 16#64).toNat = t.toNat + 16 := toNat_add_of_lt (i := 16) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- The number is in range.
    have hc : (SBool.not (.cmp .ult .W64 (.reg .rbx) (.load 5 8 8))).eval
      (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 0)).toBitVec c2.st.data) = true := hh3.2.1.1
    rw [not_eval, ult64, llen, lbx, decide_eq_true hlt] at hc
    cases hc
  · -- `CURRENT` is set.
    have hc : (SBool.or (.cmp .ult .W64 (.load 3 0 8) (.lit 2)) (.cmp .eq .W64 (.load 3 0 8) (.lit 2))).eval
      (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
        (Host.addrOf (k + 0)).toBitVec c2.st.data) = true := hh3.2.1.1
    rw [or_eval, ult64, eq64, lcur, hu, decide_eq_false (by show ¬ t.toNat + 16 < 2; omega),
      decide_eq_false fun h0 ↦ by
        have h0 := congrArg BitVec.toNat h0
        rw [hu] at h0
        have : ((Sym.lit 2).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
          (Host.addrOf (k + 0)).toBitVec c2.st.data)).toNat = 2 := rfl
        omega] at hc
    cases hc
  have hO3 : writesOk w12.S1 = true := by decide +kernel
  have hF3 := hF2.walk hk h2 hs hR (o' := 8) hh3.1 ha3 hv3 hO3 (by decide +kernel)
  have hpc3 : c3.st.pc = Host.addrOf (k + 27) := ha3.pc.trans hh3.2.2
  have once3 := hv3.word hh3.1 hwf2 (r := 4) rfl (show 8 + 4 ≤ 12 by decide) (by decide +kernel) hO3
    (fun j hj ↦ hR.own _ m4 (8 + j) (show 8 + j < 12 by omega)) once2
  have cur3 := hv3.word hh3.1 hwf2 (r := 3) rfl (Nat.le_refl (0 + 8)) (by decide +kernel) hO3
    (fun j hj ↦ by rw [Nat.zero_add]; exact hR.own _ m3 j hj) cur2
  have wid3 := written hh3.1 ha3 (r := 1) (o := 0) (n := 8) (b := tb + addrOf workerIdDtpoffLabel) (sz := 8) rfl
    (by decide) (v := .reg .rbx) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    fun j hj ↦ by rw [Nat.zero_add]; exact hR.own _ m1 j hj
  rw [lbx] at wid3
  have itk3 := written hh3.1 ha3 (r := 2) (o := 0) (n := 1) (b := tb + addrOf inTaskDtpoffLabel) (sz := 1) rfl
    (by decide) (v := .lit 1) (by decide +kernel) (by show (BitVec.ofNat 64 1).toNat < 256 ^ 1; decide)
    fun j hj ↦ by rw [Nat.zero_add]; exact hR.own _ m2 j hj
  have h133 : reg c3.st.data .r13 = e := by
    refine (ha3.reg hh3.1 (r := .r13) (v := .bin .add .W64 (.load 5 0 8) (.bin .mul .W64
      (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))) rfl).trans ?_
    rw [add64, mul64, add64, mul64, larr, lbx]
    exact entry_addr.trans he
  have h143 : reg c3.st.data .r14 = pool := by
    refine (ha3.reg hh3.1 (r := .r14) (v := .ptr 5 (-576)) rfl).trans ?_
    show pool + 576#64 + BitVec.ofInt 64 (-576) = pool
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have hbx3 : reg c3.st.data .rbx = i := (ha3.reg hh3.1 (r := .rbx) (v := .reg .rbx) rfl).trans hbx2
  have h153 : reg c3.st.data .r15 = tb := ha3.reg hh3.1 (r := .r15) (v := .var 0) rfl
  have tri3 := written hh3.1 ha3 (r := 0) (o := 64) (n := 8) (b := frameOf c.st.data 128) (sz := 136) rfl (by decide)
    (v := .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun j hj ↦ frame_own hk (by omega)
  rw [add64, mul64, lbx] at tri3
  have htri : i + i * (Sym.lit 2).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 0)).toBitVec c2.st.data) = i * 3#64 := by
    show i + i * 2#64 = i * 3#64
    bv_omega
  rw [htri] at tri3
  -- The count.
  refine h3.count hs hp (i := 27) (r := .rax) (off := 16) (inc := true) (a := t) (by decide +kernel) hpc3
    ((ha3.reg hh3.1 (r := .rax) (v := .load 3 0 8) rfl).trans lcur) hal haA hg hK'
    (fun x d hx ↦ by
      obtain ⟨n, hw, hlt⟩ := hn x d hx
      exact ⟨n, hw, hlt, fun h0 ↦ nomatch h0⟩) (fun x d d' n hx hw hw' hso ↦ hput x d d' n hx hw hw' hso) hgu
    fun c4 h4 hnx hzf hsf ↦ ?_
  have keep4 : ∀ {a : BitVec 64} {n v : Nat}, (∀ j < n, M (a + BitVec.ofNat 64 j)) → WordAt c3.st.data.dmem a n v →
      WordAt c4.st.data.dmem a n v := fun hM hw ↦ hw.of_agree fun j hj ↦ hnx.mem _ (hM j hj)
  have hF4 : Frm M 128 B (own tb e) [] c.st.data 8 c4.st.data :=
    ⟨(hnx.regs .rsp List.not_mem_nil).trans hF3.rsp, fun o ho ↦ by
      obtain rfl := List.mem_singleton.mp ho
      exact keep4 (fun j hj ↦ by rw [addr_add]; exact frame_own hk (by omega)) (hF3.saved _ ho),
      fun q hq a1 a2 ↦ (hnx.mem q hq).trans (hF3.same q hq a1 a2)⟩
  -- To the call of `initialize`.
  refine h4.body hs hK' hk hR hp (vars := fun _ ↦ tb) (j := 251) w28 (by decide +kernel) hnx.pc
    (body_match rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨hF4.rsp, ((hnx.regs .r13 List.not_mem_nil).trans h133).trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨keep4 (fun j (hj : j < 4) ↦ by rw [addr_add]; exact hR.own _ m4 (8 + j) (show 8 + j < 12 by omega)) once3,
        trivial⟩
      trivial)
    fun lf hlf s hh5 c5 h5 ha5 hv5 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The new count is positive.
    have hc := hh5.2.1.1
    have hc : (!(c4.st.data.status.sf == c4.st.data.status.of) || c4.st.data.status.zf) = true := hc
    rw [hsf, hzf] at hc
    simp at hc
  have hwf4 := body_wf (vars := fun _ ↦ tb) (ret := (Host.addrOf (k + 251)).toBitVec) hs h4 hk hR
  have hO5 : writesOk w28.S1 = true := by decide +kernel
  have hF5 := hF4.walk hk h4 hs hR (o' := 0) hh5.1 ha5 hv5 hO5 (by decide +kernel)
  obtain ⟨hpc5, hret5⟩ := hF5.callPc hk h5 ha5 hh5.2.2
  have w5 : ∀ (r o n v sz : Nat) (b : BitVec 64), (b, sz) ∈ own tb e →
      (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb) (Host.addrOf (k + 251)).toBitVec
        c4.st.data).regions[r]? = some (b, sz) → o + n ≤ sz → misses w28.S1 r o n = true →
      WordAt c3.st.data.dmem (b + BitVec.ofNat 64 o) n v → WordAt c5.st.data.dmem (b + BitVec.ofNat 64 o) n v :=
    fun r o n v sz b hb hr ho hm hw ↦ hv5.word hh5.1 hwf4 hr ho hm hO5
      (fun j hj ↦ hR.own _ hb (o + j) (show o + j < sz by omega)) (keep4 (fun j hj ↦ by
        rw [addr_add]
        exact hR.own _ hb (o + j) (show o + j < sz by omega)) hw)
  have once5 := w5 4 8 4 _ 12 e m4 rfl (by decide) (by decide +kernel) once3
  have cur5 := w5 3 0 8 _ 8 _ m3 rfl (by decide) (by decide +kernel) cur3
  have wid5 := w5 1 0 8 _ 8 _ m1 rfl (by decide) (by decide +kernel) wid3
  have itk5 := w5 2 0 1 _ 1 _ m2 rfl (by decide) (by decide +kernel) itk3
  have slot5 := written hh5.1 ha5 (r := 0) (o := 32) (n := 8) (b := frameOf c.st.data 128) (sz := 136) rfl (by decide)
    (v := .bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun j hj ↦ frame_own hk (by omega)
  have tri5 := hv5.word hh5.1 hwf4 (r := 0) (o := 64) (n := 8) (b := frameOf c.st.data 128) (sz := 136) rfl (by decide)
    (by decide +kernel) hO5 (fun j hj ↦ frame_own hk (by omega))
    (keep4 (fun j hj ↦ by rw [addr_add]; exact frame_own hk (by omega)) tri3)
  have hrax4 : reg c4.st.data .rax = t + 16#64 :=
    (hnx.regs .rax List.not_mem_nil).trans ((ha3.reg hh3.1 (r := .rax) (v := .load 3 0 8) rfl).trans lcur)
  have hslotv : (Sym.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)).eval
      (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb) (Host.addrOf (k + 251)).toBitVec c4.st.data) = t := by
    have lax : (Sym.reg .rax).eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
      (Host.addrOf (k + 251)).toBitVec c4.st.data) = t + 16#64 := hrax4
    rw [add64, lax]
    show BitVec.ofNat 64 18446744073709551600 + (t + 16#64) = t
    bv_omega
  rw [hslotv] at slot5
  -- `initialize`.
  have hk5 : Stk M c5.st.data (48 + (8 + onceFrame)) := by
    have := hk.call hF5.rsp (by decide) (by decide)
    exact this.mono (by show 168 ≤ 0 + B; omega)
  have hr5 : (rspOf c5.st.data).toNat = (frameOf c.st.data 128).toNat := by
    rw [hF5.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h168 : 48 + (8 + onceFrame) = 168 := rfl
  have hsn : (frameOf c.st.data 128 + BitVec.ofNat 64 32).toNat = (frameOf c.st.data 128).toNat + 32 :=
    toNat_add_of_lt (by omega)
  have hsw : NoWrap (frameOf c.st.data 128 + BitVec.ofNat 64 32) 8 := by unfold NoWrap; omega
  have hew := hR.wrap (e, 12) (List.mem_append_left _ m4)
  have hR5 : Ranges H M c5.st.data (48 + (8 + onceFrame))
      (Once.initRanges e (frameOf c.st.data 128 + BitVec.ofNat 64 32)) [] := by
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩,
      fun _ h ↦ absurd h List.not_mem_nil, fun r hr ↦ ?_⟩
    · simp only [Once.initRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hR.own _ m4
      · intro j hj
        rw [addr_add]
        exact frame_own hk (by have : j < 8 := hj; omega)
    · simp only [Once.initRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · intro j hj hq
        refine hR.off _ m4 j hj ?_
        rw [h168, scratchRet_iff (by omega) (by omega)] at hq
        rw [scratchRet_iff hle htop]
        omega
      · intro j hj hq
        have hj : j < 8 := hj
        rw [h168, scratchRet_iff (by omega) (by omega), addr_add, toNat_add_of_lt (by omega)] at hq
        omega
    · obtain rfl := List.mem_singleton.mp hr
      refine (apart_of_off (show 0 < 8 by decide) hew.2 hsw hew.1 fun j hj hq ↦ ?_).symm
      refine frame_ws hk hR (i := 32 + j) (by omega) ⟨_, m4, ?_⟩
      rw [← addr_add]
      exact hq
    · simp only [Once.initRanges, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hew
      · exact ⟨hsw, Nat.succ_pos 7⟩
  refine Once.init_run hs hK' h5 (S := 8) hpI hpC (Nat.le_refl 8) hk5 hR5
    ((ha5.reg hh5.1 (r := .rdi) (v := .ptr 4 0) rfl).trans (BitVec.add_zero _))
    (ha5.reg hh5.1 (r := .rsi) (v := .ptr 0 32) rfl) (hpc5.trans (hpI.label (j := 0) rfl)) slot5 ht
    (fun h0 ↦ by
      have := congrArg BitVec.toNat h0
      rw [hsn] at this
      have h00 : (0#64).toNat = 0 := rfl
      omega) once5
    (hR.ro (gotAddr "__errno_location", 8) (by simp [reads]))
    (hR.wrap (gotAddr "__errno_location", 8) (List.mem_append_right _ (by simp [reads]))).1 hvr hvw hvt
    fun c6 h6 hd6 e6 s6 o6 ↦ ?_
  -- Back from it.
  have hvs6 : ∀ q, InWords (Once.initRanges e (frameOf c.st.data 128 + BitVec.ofNat 64 32)) q → InWords (own tb e) q ∨
      ((frameOf c.st.data 128).toNat ≤ q.toNat ∧ q.toNat < (frameOf c.st.data 128).toNat + 40) := fun q ⟨r, hr, hq⟩ ↦ by
    simp only [Once.initRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl ⟨_, m4, hq⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_off hq
      have hj : j < 8 := hj
      right
      show _ ≤ (frameOf c.st.data 128 + BitVec.ofNat 64 32 + BitVec.ofNat 64 j).toNat ∧ _
      rw [addr_add, toNat_add_of_lt (by omega)]
      omega
  have hF6 := hF5.back hk (S := 48 + (8 + onceFrame)) (by omega) hd6 (lo := 40) (by decide) (by decide) hvs6
    fun j hj ↦ frame_ws hk hR hj
  -- The cells are none of `initialize`'s bytes.
  have w6 : ∀ (n v sz : Nat) (b : BitVec 64), (b, sz) ∈ own tb e → n ≤ sz → Apart b sz e 12 →
      WordAt c5.st.data.dmem (b + BitVec.ofNat 64 0) n v → WordAt c6.st.data.dmem (b + BitVec.ofNat 64 0) n v :=
    fun n v sz b hb hn hap hw ↦ hw.of_agree fun j hj ↦ by
      rw [addr_add, Nat.zero_add]
      have hj' : j < sz := Nat.lt_of_lt_of_le hj hn
      refine hd6.same _ (hR.own _ hb j hj') (fun hq ↦ hR.off _ hb j hj' ?_) fun hq ↦ ?_
      · rw [h168, scratch_iff (by omega)] at hq
        rw [scratchRet_iff hle htop]
        show _ ≤ (b + BitVec.ofNat 64 j).toNat ∧ (b + BitVec.ofNat 64 j).toNat < _
        omega
      · obtain ⟨r, hr, hq⟩ := hq
        simp only [Once.initRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact not_inRange_of_apart (hR.wrap _ (List.mem_append_left _ hb)).1 hew.1 hap
            (inRange_at (hR.wrap _ (List.mem_append_left _ hb)).1 hj') hq
        · obtain ⟨j', hj2, hx⟩ := inRange_off hq
          have hj2 : j' < 8 := hj2
          rw [addr_add] at hx
          refine frame_ws hk hR (i := 32 + j') (by omega) ⟨_, hb, ?_⟩
          rw [← hx]
          exact inRange_at (hR.wrap _ (List.mem_append_left _ hb)).1 hj'
  have hpw := hR.apart
  simp only [own, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, false_implies, implies_true] at hpw
  have wid6 := w6 8 _ 8 _ m1 (Nat.le_refl _) hpw.1.2.2 wid5
  have itk6 := w6 1 _ 1 _ m2 (Nat.le_refl _) hpw.2.1.2 itk5
  have cur6 := w6 8 _ 8 _ m3 (Nat.le_refl _) hpw.2.2 cur5
  have tri6 : WordAt c6.st.data.dmem (frameOf c.st.data 128 + BitVec.ofNat 64 64) 8 (i * 3#64).toNat :=
    tri5.of_agree fun j hj ↦ by
      rw [addr_add]
      refine hd6.same _ (frame_own hk (by omega)) (fun hq ↦ ?_) fun hq ↦ ?_
      · rw [h168, scratch_iff (by omega), toNat_add_of_lt (by omega)] at hq
        omega
      · obtain ⟨r, hr, hq⟩ := hq
        simp only [Once.initRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact frame_ws hk hR (i := 64 + j) (by omega) ⟨_, m4, hq⟩
        · obtain ⟨j', hj2, hx⟩ := inRange_off hq
          have hj2 : j' < 8 := hj2
          rw [addr_add] at hx
          have := congrArg BitVec.toNat hx
          rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at this
          omega
  have hbx6 : reg c6.st.data .rbx = i :=
    (hd6.saved .rbx rfl).trans ((ha5.reg hh5.1 (r := .rbx) (v := .reg .rbx) rfl).trans
      ((hnx.regs .rbx List.not_mem_nil).trans hbx3))
  have h156 : reg c6.st.data .r15 = tb :=
    (hd6.saved .r15 rfl).trans ((ha5.reg hh5.1 (r := .r15) (v := .reg .r15) rfl).trans
      ((hnx.regs .r15 List.not_mem_nil).trans h153))
  -- To the first load of the generation.
  refine h6.body hs hK' hk hR hp (vars := fun _ ↦ tb) (j := 0) w251 (by decide +kernel) (hd6.pc.trans hret5)
    (body_match rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hF6.rsp, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨s6, trivial⟩ trivial) fun lf hlf s hh7 c7 h7 ha7 hv7 ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hwf6 := body_wf (vars := fun _ ↦ tb) (ret := (Host.addrOf (k + 0)).toBitVec) hs h6 hk hR
  have hO7 : writesOk w251.S0 = true := by decide +kernel
  have hF7 := hF6.walk hk h6 hs hR (o' := 8) hh7.1 ha7 hv7 hO7 (by decide +kernel)
  have w7 : ∀ (r o n v sz : Nat) (b : BitVec 64), (b, sz) ∈ own tb e →
      (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb) (Host.addrOf (k + 0)).toBitVec
        c6.st.data).regions[r]? = some (b, sz) → o + n ≤ sz → misses w251.S0 r o n = true →
      WordAt c6.st.data.dmem (b + BitVec.ofNat 64 o) n v → WordAt c7.st.data.dmem (b + BitVec.ofNat 64 o) n v :=
    fun r o n v sz b hb hr ho hm hw ↦ hv7.word hh7.1 hwf6 hr ho hm hO7
      (fun j hj ↦ hR.own _ hb (o + j) (show o + j < sz by omega)) hw
  have un0 : ∀ {a : BitVec 64} {n v : Nat}, WordAt c7.st.data.dmem (a + BitVec.ofNat 64 0) n v →
      WordAt c7.st.data.dmem a n v := fun hw ↦ by
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
  have h147 : reg c7.st.data .r14 = pool := by
    refine (ha7.reg hh7.1 (r := .r14) (v := .reg .r14) rfl).trans ((hd6.saved .r14 rfl).trans ?_)
    exact (ha5.reg hh5.1 (r := .r14) (v := .reg .r14) rfl).trans ((hnx.regs .r14 List.not_mem_nil).trans h143)
  have hat := atomic_load (S := init []) (env := Env.ofMachine c7.st.data [] (fun _ ↦ 0) 0) (st := c7.st) (i := 51)
    (x := .reg .r14) (n := 8) hp (by decide +kernel)
    (match_ofMachine trivial (known := []) trivial (labels := []) trivial (bounds := []) trivial (aliases := [])
      trivial)
    (ha7.pc.trans hh7.2.2)
  have l14 : (Sym.reg .r14).eval (Env.ofMachine c7.st.data [] (fun _ ↦ 0) 0) = pool := h147
  rw [l14] at hat
  refine cont c7 h7 hat (un0 (w7 1 0 8 _ 8 _ m1 rfl (by decide) (by decide +kernel) wid6))
    (un0 (w7 2 0 1 _ 1 _ m2 rfl (by decide) (by decide +kernel) itk6))
    (un0 (w7 3 0 8 _ 8 _ m3 rfl (by decide) (by decide +kernel) cur6))
    (un0 (w7 4 0 8 _ 12 _ m4 rfl (by decide) (by decide +kernel) (at0 e6)))
    (w7 4 8 4 _ 12 _ m4 rfl (by decide) (by decide +kernel) o6) hF7.same ?_
  have fr7 : ∀ (o : Nat) (v : Sym) (x : BitVec 64), o + 8 ≤ 136 → (∀ j < 8, findWrite 0 (o + j) w251.S0.mem =
      some (v, j)) → v.eval (bodyEnv c.st.data 128 (own tb e) (reads pool) (fun _ ↦ tb)
        (Host.addrOf (k + 0)).toBitVec c6.st.data) = x →
      WordAt c7.st.data.dmem (frameOf c.st.data 128 + BitVec.ofNat 64 o) 8 x.toNat := fun o v x ho hw hx ↦ by
    have := written hh7.1 ha7 (r := 0) (o := o) (n := 8) (b := frameOf c.st.data 128) (sz := 136) rfl ho (v := v) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun j hj ↦ frame_own hk (by omega)
    rwa [hx] at this
  refine ⟨ha7.pc.trans hh7.2.2, hF7.rsp, h147, ha7.reg hh7.1 (r := .r15) (v := .ptr 0 40) rfl,
    ha7.reg hh7.1 (r := .r13) (v := .lit 0) rfl, fun v hv ↦ ?_, fun v hv ↦ ?_,
    fr7 16 (.reg .rbx) i (by decide) (by decide +kernel) hbx6,
    fr7 24 (.bin .add .W64 (.reg .r15) (.label currentDtpoffLabel)) _ (by decide) (by decide +kernel) ?_,
    hv7.word hh7.1 hwf6 (r := 0) (o := 64) (n := 8) (b := frameOf c.st.data 128) (sz := 136) rfl (by decide)
      (by decide +kernel) hO7 (fun j hj ↦ frame_own hk (by omega)) tri6⟩
  · exact (ha7.reg hh7.1 (r := .rbx) (v := .load 6 0 8) rfl).trans (load_reg rfl (hro c6 _ h6 (gotAddr "syscall", 8)
      (by simp [reads]) 0 8 _ (Nat.le_refl 8) (at0 hv)))
  · exact (ha7.reg hh7.1 (r := .rbp) (v := .load 7 0 8) rfl).trans (load_reg rfl (hro c6 _ h6
      (gotAddr "__errno_location", 8) (by simp [reads]) 0 8 _ (Nat.le_refl 8) (at0 hv)))
  · rw [add64]
    show reg c6.st.data .r15 + _ = _
    rw [h156]
    rfl

end

end

end ProverAsm.Runtime.Worker.Main
