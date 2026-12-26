module

public import ProverAsm.Runtime.X64.Worker.StartWalks
public meta import ProverAsm.Runtime.X64.Worker.StartWalks
public import ProverAsm.Runtime.X64.Worker.Know
public import ProverAsm.Runtime.X64.Worker.Libc
import all Kraken.X64.Semantics

/-!
# `thread_start`, up to the call of the closure

`thread_start` (at `406614` of the pinned assembly) takes a reference to its `Thread` `t`, sets `ID` and `CURRENT`, sets
the key of the thread-local destructors' guard (`DTORS`, by `LazyKey::lazy_init` if no thread has made it), names the
thread, drops its reference, frees the start block and calls the closure. `start_run` ends at that call.

- `Img`: what it reads of the image and of the `Thread`;
- `Loc`: what every cut before the `free` knows; `At`: with the registers of the body;
- `to_key`: from the entry to the key set; `to_name`: from there to the name set; `to_shim`: the rest.
-/

namespace ProverAsm.Runtime.Worker.Start

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Runtime.ThreadStart (code jumpTargets)

@[expose] public section

/-- `CURRENT` and `ID` of this thread. -/
abbrev curC [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf currentDtpoffLabel
abbrev idC [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf threadIdDtpoffLabel

/-- The function's own ranges, up to the `free`. -/
def ws [Kraken.Labels] (tb arg : BitVec 64) : List (BitVec 64 × Nat) := [(arg, 24), (curC tb, 8), (idC tb, 8)]

/-- Its read-only ranges. -/
def rs [Kraken.Labels] (t : BitVec 64) : List (BitVec 64 × Nat) :=
  [(t + 16#64, 24), (addrOf startVtableLabel, 32), (gotAddr "pthread_setspecific", 8), (gotAddr "pthread_self", 8),
    (gotAddr "pthread_setname_np", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8)]

/-- The words of the start block. -/
def blkW : List (Nat × Nat) := [(0, 8), (8, 8), (16, 8)]
def blkF [Kraken.Labels] (t cl : BitVec 64) (o : Nat) : Nat :=
  if o = 0 then t.toNat else if o = 8 then cl.toNat else (addrOf startVtableLabel).toNat

/-- **What the function reads of the image and of the `Thread`**: the vtable's call, the GOT slots, the name's address
`np` and length `nl` with its zero byte; a name is read-only. -/
structure Img [Kraken.Labels] (ro : BitVec 64 → Prop) (d1 : DataMem) (t np : BitVec 64) (nl : Nat) : Prop where
  shim : WordAt d1 (addrOf startVtableLabel + BitVec.ofNat 64 24) 8 (Kraken.label! startCallLabel).toBitVec.toNat
  slot : ∀ l ∈ slots, WordAt d1 (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  name : WordAt d1 (t + 16#64 + BitVec.ofNat 64 8) 8 np.toNat
  len : WordAt d1 (t + 16#64 + BitVec.ofNat 64 16) 8 nl
  bytes : np ≠ 0#64 → 1 ≤ nl ∧ NoWrap np nl ∧ ∀ i < nl, ro (np + BitVec.ofNat 64 i)

/-- **What every cut before the `free` knows**: the frame, the start block; `CURRENT` is `t`'s if `b`; `CURRENT` and
`ID` are `0` if `z`. -/
structure Loc [Kraken.Labels] (M : BitVec 64 → Prop) (B : Nat) (m0 : MachineData) (tb arg t cl : BitVec 64) (b z : Bool)
    (o : Nat) (m : MachineData) : Prop where
  frm : Frm M 80 B (ws tb arg) [] m0 o m
  rbp : reg m .rbp = frameOf m0 80 + 72#64
  blk : Words m.dmem arg blkW (blkF t cl)
  cur : b = true → WordAt m.dmem (curC tb + BitVec.ofNat 64 0) 8 (t + 16#64).toNat
  zero : z = true → WordAt m.dmem (curC tb + BitVec.ofNat 64 0) 8 0 ∧ WordAt m.dmem (idC tb + BitVec.ofNat 64 0) 8 0

/-- With the registers of the body. -/
structure At [Kraken.Labels] (M : BitVec 64 → Prop) (B : Nat) (m0 : MachineData) (tb arg t cl : BitVec 64) (b : Bool)
    (o : Nat) (m : MachineData) : Prop where
  loc : Loc M B m0 tb arg t cl b false o m
  rbx : reg m .rbx = arg
  r14 : reg m .r14 = tb
  r15 : reg m .r15 = t

/-- A leaf keeps `Loc`. -/
def locOk (S : SState) (o : Nat) (b z : Bool) : Bool :=
  bodyOk S [] 80 o && misses S 1 0 24 && S.reg .rbp == some (.ptr 0 72) && (!b || misses S 2 0 8) &&
    (!z || (misses S 2 0 8 && misses S 3 0 8))

/-- A leaf keeps `At`. -/
def atOk (S : SState) (o : Nat) (b : Bool) : Bool :=
  locOk S o b false && S.reg .rbx == some (.ptr 1 0) && S.reg .r14 == some (.var 0) &&
    S.reg .r15 == some (.ptr 4 (-16))

/-- What `DTORS` says of the key: none if it is `0`. -/
def keyOf (v : BitVec 64) : Option (BitVec 64) := if v = 0#64 then none else some v

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [9] 0 S0
sym_walk w10 := run code jumpTargets [98] 10 S10
sym_walk w15 := run code jumpTargets [86, 100] 15 S15
sym_walk w87 := run code jumpTargets [27, 89] 87 (body 8)
sym_walk w27 := run code jumpTargets [] 27 (body 8)
sym_walk w89 := run code jumpTargets [] 89 (body 8)
sym_walk w91 := run code jumpTargets [] 91 (body 8)
sym_walk w30 := run code jumpTargets [32, 96] 30 (body 8)
sym_walk w94 := run code jumpTargets [32, 96] 94 (body 8)
sym_walk w32 := run code jumpTargets [50, 57] 32 (body 8)
sym_walk w50 := run code jumpTargets [] 50 (body 8)
sym_walk w54 := run code jumpTargets [57] 54 (body 8)
sym_walk w57 := run code jumpTargets [60] 57 (body 8)
sym_walk w61 := run code jumpTargets [62] 61 S61
sym_walk w67 := run code jumpTargets [] 67 S67

public section

theorem t16 (t : BitVec 64) : t + 16#64 + BitVec.ofInt 64 (-16) = t := by
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- Two places that hold the same word hold the same bytes. -/
theorem byte_eq {d d' : DataMem} {a b x : BitVec 64} {n i : Nat} (h : WordAt d a n x.toNat) (h' : WordAt d' b n x.toNat)
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = d'.get? (b + BitVec.ofNat 64 i) := by
  have h1 := (at0 h).bytes i hi
  have h2 := (at0 h').bytes i hi
  rw [Nat.zero_add] at h1 h2
  rw [h1, h2]

/-- A byte of a zero word. -/
theorem byte_zero {d : DataMem} {a : BitVec 64} {n i : Nat} (h : WordAt d a n 0) (hi : i < n) :
    d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  have h1 := WordAt.bytes (x := 0#64) (at0 h) i hi
  rw [Nat.zero_add] at h1
  rw [h1]
  simp [byteOf]

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c c' : OneThread X}
  {B k x0 : Nat} {tb arg t cl np : BitVec 64} {nl : Nat} {Post : OneThread X → Prop} {m0 : MachineData}
  {ret : BitVec 64}
  {b z : Bool} {o : Nat}

omit [Host] in
theorem cell_eval [Kraken.Labels] {env : Env} {l : Label} (h : env.vars 0 = tb) :
    (cell l).eval env = tb + addrOf l := by
  show (Sym.bin .add .W64 (.var 0) (.label l)).eval env = _
  rw [add64]
  show env.vars 0 + _ = _
  rw [h]
  rfl

/-- A read-only word, now. -/
theorem ro_word (h : Ok rt Pk H I M0 σ1 d1 M K c) (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t))
    {r : BitVec 64 × Nat} (hr : r ∈ rs t) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt d1 (r.1 + BitVec.ofNat 64 o) n v) :
    WordAt c.st.data.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ h.ro _ (by rw [addr_add]; exact hR.ro r hr (o + i) (by omega))

/-- **The machine meets a state of the walks.** -/
theorem st_match (h : Ok rt Pk H I M0 σ1 d1 M K c) (hk : Stk M m0 (80 + B))
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t))
    (hI : Img H.ro d1 t np nl) (hb : Words c.st.data.dmem arg blkW (blkF t cl)) {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun p ↦ c.st.data.regs.get64 p.1 =
      p.2.eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data)) regs) :
    Match (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) (st regs) c.st.data := by
  have hal : ∀ o : Nat, o % 16 = 8 → o < 88 → (frameOf m0 80 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 :=
    fun o ho ho' ↦ by
      have h1 := hk.le
      have h2 := hk.top
      have h3 := hk.align
      have hf := frame_toNat hk
      rw [BitVec.ofInt_natCast, toNat_add_of_lt (by omega)]
      omega
  have hsl : ∀ l ∈ slots, (gotAddr l, 8) ∈ rs t → WordAt c.st.data.dmem (gotAddr l + BitVec.ofNat 64 0) 8
      (Kraken.label! l).toBitVec.toNat := fun l hl hm ↦
    ro_word h hR hm (show 0 + 8 ≤ 8 by decide) (at0 (hI.slot l hl))
  have b0 : WordAt c.st.data.dmem (arg + BitVec.ofNat 64 0) 8
      ((Sym.ptr 4 (-16)).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data)).toNat := by
    rw [show (Sym.ptr 4 (-16)).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) = t from t16 t]
    exact hb (0, 8) (by simp [blkW])
  have b16 : WordAt c.st.data.dmem (arg + BitVec.ofNat 64 16) 8
      ((Sym.ptr 5 0).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data)).toNat := by
    rw [show (Sym.ptr 5 0).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) =
      addrOf startVtableLabel from
      BitVec.add_zero _]
    exact hb (16, 8) (by simp [blkW])
  exact body_match rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ hr
    ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨(cell_eval rfl).trans (BitVec.add_zero _).symm, (cell_eval rfl).trans (BitVec.add_zero _).symm, trivial⟩
    ⟨b0, b16, ro_word h hR (r := (addrOf startVtableLabel, 32)) (by simp [rs]) (show 24 + 8 ≤ 32 by decide) hI.shim,
      hsl _ (by simp [slots]) (by simp [rs]), hsl _ (by simp [slots]) (by simp [rs]),
      hsl _ (by simp [slots]) (by simp [rs]), hsl _ (by simp [slots]) (by simp [rs]),
      hsl _ (by simp [slots]) (by simp [rs]), trivial⟩
    ⟨align_fact (hal 24 (by decide) (by decide)), align_fact (hal 8 (by decide) (by decide)), trivial⟩

/-- **`Loc` after a walk.** -/
theorem Loc.walk (hk : Stk M m0 (80 + B)) (hL : Loc M B m0 tb arg t cl b z o c.st.data) {S : SState} {s : MachineState}
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hs : Setting rt Pk H I M0)
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t))
    (hm : Match (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) S s.data) (ha : After M s c')
    (hv : Moved M (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) S c c') (hO : writesOk S = true)
    {o' : Nat} {b' z' : Bool} (hS : locOk S o' b' z' = true) (hb : b' = true → b = true) (hz : z' = true → z = true) :
    Loc M B m0 tb arg t cl b' z' o' c'.st.data := by
  have hwf := body_wf (vars := fun _ ↦ tb) (ret := ret) hs h hk hR
  simp only [locOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hS
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hS
  have w2 : ∀ v, misses S 2 0 8 = true → WordAt c.st.data.dmem (curC tb + BitVec.ofNat 64 0) 8 v →
      WordAt c'.st.data.dmem (curC tb + BitVec.ofNat 64 0) 8 v := fun v hS ↦
    hv.word hm hwf (r := 2) rfl (Nat.le_refl (0 + 8)) hS hO fun i hi ↦ by
      rw [Nat.zero_add]
      exact hR.own (curC tb, 8) (by simp [ws]) i hi
  have w3 : ∀ v, misses S 3 0 8 = true → WordAt c.st.data.dmem (idC tb + BitVec.ofNat 64 0) 8 v →
      WordAt c'.st.data.dmem (idC tb + BitVec.ofNat 64 0) 8 v := fun v hS ↦
    hv.word hm hwf (r := 3) rfl (Nat.le_refl (0 + 8)) hS hO fun i hi ↦ by
      rw [Nat.zero_add]
      exact hR.own (idC tb, 8) (by simp [ws]) i hi
  refine ⟨hL.frm.walk hk h hs hR hm ha hv hO h1, ha.reg hm h3, fun o ho ↦ ?_, fun hb' ↦ ?_, fun hz' ↦ ?_⟩
  · have h6 : o.1 + o.2 ≤ 24 := by
      simp only [blkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> decide
    have h7 : misses S 1 o.1 o.2 = true := List.all_eq_true.mpr fun w hw ↦ by
      have := List.all_eq_true.mp h2 w hw
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this ⊢
      omega
    exact hv.word hm hwf (r := 1) (b := arg) (sz := 24) rfl h6 h7 hO
      (fun i hi ↦ hR.own (arg, 24) (by simp [ws]) _ (show _ < 24 by omega)) (hL.blk o ho)
  · exact w2 _ (h4.resolve_left (by simp [hb'])) (hL.cur (hb hb'))
  · have h6 := h5.resolve_left (by simp [hz'])
    exact ⟨w2 _ h6.1 (hL.zero (hz hz')).1, w3 _ h6.2 (hL.zero (hz hz')).2⟩

/-- **`Loc` across a call** that wrote at most the frame's bytes below `40`. -/
theorem Loc.back (hk : Stk M m0 (80 + B)) (hL : Loc M B m0 tb arg t cl b z 0 c.st.data)
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t)) {S : Nat} {vs : List (BitVec 64 × Nat)} (hS : S ≤ B)
    (hd : Done M S vs c.st.data c'.st)
    (hvs : ∀ q, InWords vs q → (frameOf m0 80).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 80).toNat + 40) :
    Loc M B m0 tb arg t cl b z 8 c'.st.data := by
  have same : ∀ r ∈ ws tb arg, ∀ i < r.2, c'.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      c.st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦
    ws_back hk hR hL.frm.rsp hS hd (by decide) hvs hr hi
  have cell : ∀ a v, (a, 8) ∈ ws tb arg → WordAt c.st.data.dmem (a + BitVec.ofNat 64 0) 8 v →
      WordAt c'.st.data.dmem (a + BitVec.ofNat 64 0) 8 v := fun a v ha hw ↦ hw.of_agree fun i hi ↦ by
    rw [addr_add, Nat.zero_add]
    exact same _ ha i hi
  refine ⟨hL.frm.back hk hS hd (lo := 40) (by decide) (by decide) (fun q hq ↦ .inr (hvs q hq))
    fun i hi ↦ frame_ws hk hR hi, (hd.saved .rbp rfl).trans hL.rbp, fun o ho ↦ (hL.blk o ho).of_agree fun i hi ↦ ?_,
    fun hb ↦ cell _ _ (by simp [ws]) (hL.cur hb),
    fun hz ↦ ⟨cell _ _ (by simp [ws]) (hL.zero hz).1, cell _ _ (by simp [ws]) (hL.zero hz).2⟩⟩
  rw [addr_add]
  refine same (arg, 24) (by simp [ws]) _ ?_
  simp only [blkW, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> (show _ < 24; simp only at hi ⊢; omega)

/-- **`Loc` across an atomic access.** -/
theorem Loc.next (hk : Stk M m0 (80 + B)) (hL : Loc M B m0 tb arg t cl b z o c.st.data)
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t)) {j : Nat} {R : List Reg64} (hn : Next M j R c c')
    (h1 : Reg64.rsp ∉ R) (h2 : Reg64.rbp ∉ R) : Loc M B m0 tb arg t cl b z o c'.st.data := by
  have cell : ∀ a v, (a, 8) ∈ ws tb arg → WordAt c.st.data.dmem (a + BitVec.ofNat 64 0) 8 v →
      WordAt c'.st.data.dmem (a + BitVec.ofNat 64 0) 8 v := fun a v ha hw ↦ hw.of_agree fun i hi ↦ by
    rw [addr_add, Nat.zero_add]
    exact hn.mem _ (hR.own _ ha i hi)
  refine ⟨⟨(hn.regs _ h1).trans hL.frm.rsp, fun p hp ↦ (hL.frm.saved p hp).of_agree fun i hi ↦ ?_,
    fun q hq a1 a2 ↦ (hn.mem q hq).trans (hL.frm.same q hq a1 a2)⟩, (hn.regs _ h2).trans hL.rbp,
    fun o ho ↦ (hL.blk o ho).of_agree fun i hi ↦ ?_, fun hb ↦ cell _ _ (by simp [ws]) (hL.cur hb),
    fun hz ↦ ⟨cell _ _ (by simp [ws]) (hL.zero hz).1, cell _ _ (by simp [ws]) (hL.zero hz).2⟩⟩
  · obtain rfl := List.mem_singleton.mp hp
    rw [addr_add]
    exact hn.mem _ (frame_own hk (by have : i < 8 := hi; show 80 + i < 80 + 8; omega))
  · rw [addr_add]
    refine hn.mem _ (hR.own (arg, 24) (by simp [ws]) _ ?_)
    simp only [blkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> (show _ < 24; simp only at hi ⊢; omega)

/-- **`At` across a call.** -/
theorem At.back (hk : Stk M m0 (80 + B)) (hA : At M B m0 tb arg t cl b 0 c.st.data)
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t)) {S : Nat} {vs : List (BitVec 64 × Nat)} (hS : S ≤ B)
    (hd : Done M S vs c.st.data c'.st)
    (hvs : ∀ q, InWords vs q → (frameOf m0 80).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 80).toNat + 40) :
    At M B m0 tb arg t cl b 8 c'.st.data :=
  ⟨hA.loc.back hk hR hS hd hvs, (hd.saved .rbx rfl).trans hA.rbx, (hd.saved .r14 rfl).trans hA.r14,
    (hd.saved .r15 rfl).trans hA.r15⟩

omit [Host] in
/-- A call that writes nothing of the caller's. -/
theorem no_vs {P : BitVec 64 → Prop} : ∀ q, InWords ([] : List (BitVec 64 × Nat)) q → P q :=
  fun _ ⟨_, hr, _⟩ ↦ nomatch hr

/-- **A walk of the body** from a cut. -/
theorem At.run (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hk : Stk M m0 (80 + B)) (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t)) (hI : Img H.ro d1 t np nl)
    (hp : NativeRustcX64.Placed code k) (hA : At M B m0 tb arg t cl b 8 c.st.data) {cs : List Nat} {i j : Nat}
    {lv : List Leaf}
    (hw : run code jumpTargets cs i (body 8) = some lv) (hlv : stopsAt j lv = true)
    (hpc : c.st.pc = Host.addrOf (k + i))
    (cont : ∀ lf ∈ lv, ∀ s,
      lf.Holds (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + j)).toBitVec c.st.data) k s →
      ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' →
        Moved M (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + j)).toBitVec c.st.data) lf.S c c' →
        (∀ o' b', atOk lf.S o' b' = true → (b' = true → b = true) → At M B m0 tb arg t cl b' o' c'.st.data) →
        Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c := by
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := j) hw hlv hpc
    (st_match h hk hR hI hA.loc.blk ⟨hA.loc.frm.rsp, hA.loc.rbp, hA.rbx.trans (BitVec.add_zero _).symm, hA.r14,
      hA.r15.trans (t16 t).symm, trivial⟩) fun lf hlf s hh c' hc' ha hv ↦ cont lf hlf s hh c' hc' ha hv
        fun o' b' hS hb ↦ ?_
  have hO : writesOk lf.S = true := by
    have := List.all_eq_true.mp hlv lf hlf
    rw [Bool.and_eq_true] at this
    exact this.1
  simp only [atOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hS
  exact ⟨hA.loc.walk hk h hs hR hh.1 ha hv hO h1 hb (fun h ↦ nomatch h), (ha.reg hh.1 h2).trans (BitVec.add_zero _),
    ha.reg hh.1 h3, (ha.reg hh.1 h4).trans (t16 t)⟩

/-- The callee's stack at a call from the body. -/
theorem Loc.stk (hk : Stk M m0 (80 + B)) (hL : Loc M B m0 tb arg t cl b z 0 c.st.data) : Stk M c.st.data B := by
  have := hk.call hL.frm.rsp (by decide) (by decide)
  rwa [Nat.zero_add] at this

omit [Host] in
/-- A callee's stack is on the function's. -/
theorem scr_sub (hk : Stk M m0 (80 + B)) {m : MachineData} (hr : rspOf m = frameOf m0 80 + BitVec.ofNat 64 0)
    {q : BitVec 64} (hq : scratch m B q) : scratch m0 (80 + B) q := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hr
  rw [scratch_iff (by rw [hr]; omega), hr] at hq
  rw [scratch_iff h1]
  omega

omit [Host] in
theorem scr_ret {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {q : BitVec 64} (hq : scratch m n q) : scratchRet m n q := by
  rw [scratch_iff h1] at hq
  rw [scratchRet_iff h1 h2]
  omega

/-! ## The name -/

/-- **From the copy of the name to the name set**: the copied 16 bytes end with a zero. -/
theorem from50 (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hk : Stk M m0 (80 + B)) (hT : rt.budget ≤ B) (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t))
    (hI : Img H.ro d1 t np nl) (hp : NativeRustcX64.Placed code k) (hA : At M B m0 tb arg t cl true 8 c.st.data)
    (hpc : c.st.pc = Host.addrOf (k + 50))
    (hz : c.st.data.dmem.get? (frameOf m0 80 + BitVec.ofNat 64 (32 + 7)) = some 0)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → c'.st.pc = Host.addrOf (k + 57) →
      At M B m0 tb arg t cl true 8 c'.st.data → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have hf := frame_toNat hk
  refine hA.run hs hK h hk hR hI hp (j := 54) w50 (by decide +kernel) hpc fun lf hlf s hh c1 h1 ha hv hat ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hA1 := hat 0 true (by decide +kernel) id
  obtain ⟨hpc1, hret1⟩ := hA1.loc.frm.callPc hk h1 ha hh.2.2
  -- The copy's last byte.
  have src : WordAt c.st.data.dmem (frameOf m0 80 + BitVec.ofNat 64 32) 8 ((Sym.load 0 32 8).eval
      (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 54)).toBitVec c.st.data)).toNat := by
    have hw : WordAt c.st.data.dmem (frameOf m0 80 + BitVec.ofNat 64 32) 8 _ := wordAt_self fun i hi ↦
      (h.mem _ (.inl (by rw [addr_add]; exact frame_own hk (by omega)))).1
    rw [load_eval rfl hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))]
    exact hw
  have dst := written hh.1 ha (r := 0) (o := 16) (n := 8) (b := frameOf m0 80) (sz := 88) rfl (by decide)
    (v := .load 0 32 8) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    fun i hi ↦ frame_own hk (by omega)
  have hz1 : c1.st.data.dmem.get? (frameOf m0 80 + BitVec.ofNat 64 (16 + 7)) = some 0 := by
    rw [← addr_add, byte_eq dst src (by decide), addr_add]
    exact hz
  refine h1.pself hs hK hT (hA1.loc.stk hk) hpc1 fun c2 h2 hb ↦ ?_
  have hA2 := hA1.back hk hR (Nat.le_refl _) hb.done no_vs
  have hz2 : WordAt c2.st.data.dmem (frameOf m0 80 + BitVec.ofNat 64 23) 1 0 := wordAt_of_digits (by decide)
    fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [addr_add]
      exact (hb.same _ (frame_own hk (by decide)) (frame_off hk hA1.loc.frm.rsp (Nat.zero_le _) (by decide)
        (by omega))).trans hz1
  refine hA2.run hs hK h2 hk hR hI hp (j := 57) w54 (by decide +kernel) (hb.pc.trans hret1)
    fun lf hlf s hh3 c3 h3 ha3 hv3 hat3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hA3 := hat3 0 true (by decide +kernel) id
  obtain ⟨hpc3, hret3⟩ := hA3.loc.frm.callPc hk h3 ha3 hh3.2.2
  have hz3 := hv3.word hh3.1 (body_wf (vars := fun _ ↦ tb) hs h2 hk hR) (r := 0) (o := 23) (n := 1) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (fun i hi ↦ frame_own hk (by omega)) hz2
  refine h3.setname hs hK hT (hA3.loc.stk hk) hpc3 (a := frameOf m0 80 + BitVec.ofNat 64 8)
    (ha3.reg hh3.1 (r := .rsi) (v := .ptr 0 8) rfl) (by unfold NoWrap; rw [toNat_add_of_lt (by omega)]; omega)
    (fun i hi ↦ by rw [addr_add]; exact frame_own hk (by omega)) ⟨15, by decide, ?_⟩ fun c4 h4 hb4 ↦
      cont c4 h4 (hb4.pc.trans hret3) (hA3.back hk hR (Nat.le_refl _) hb4.done no_vs)
  have := byte_zero hz3 (i := 0) (by decide)
  rw [addr_add] at this ⊢
  exact this

/-- **From the key set to the name set**: `CURRENT` is this thread's. -/
theorem to_name (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hk : Stk M m0 (80 + B)) (hT : rt.budget ≤ B) (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t))
    (hI : Img H.ro d1 t np nl) (hp : NativeRustcX64.Placed code k) (hA : At M B m0 tb arg t cl false 8 c.st.data)
    (hpc : c.st.pc = Host.addrOf (k + 32))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → c'.st.pc = Host.addrOf (k + 57) →
      At M B m0 tb arg t cl true 8 c'.st.data → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have hf := frame_toNat hk
  have m4 : (t + 16#64, 24) ∈ rs t := by simp [rs]
  have lnp : ∀ ret, (Sym.load 4 8 8).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) = np :=
    fun ret ↦ load_reg rfl (ro_word h hR m4 (show 8 + 8 ≤ 24 by decide) hI.name)
  have lnl : ∀ ret, (Sym.load 4 16 8).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) ret c.st.data) =
      BitVec.ofNat 64 nl := fun ret ↦ load_eval rfl (ro_word h hR m4 (show 16 + 8 ≤ 24 by decide) hI.len)
  have hnl : nl < 2 ^ 64 := hI.len.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  refine hA.run hs hK h hk hR hI hp (j := 50) w32 (by decide +kernel) hpc fun lf hlf s hh c1 h1 ha hv hat ↦ ?_
  have up : ∀ {o' : Nat}, (∀ i < 8, findWrite 2 (0 + i) lf.S.mem = some (.ptr 4 0, i)) →
      At M B m0 tb arg t cl false o' c1.st.data → At M B m0 tb arg t cl true o' c1.st.data := fun hw hA1 ↦ by
    have hw := written hh.1 ha (r := 2) (o := 0) (n := 8) (b := curC tb) (sz := 8) rfl (by decide) (v := .ptr 4 0) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ by
        rw [Nat.zero_add]
        exact hR.own (curC tb, 8) (by simp [ws]) i hi
    rw [show (Sym.ptr 4 0).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 50)).toBitVec
      c.st.data) = t + 16#64 from BitVec.add_zero _] at hw
    exact ⟨⟨hA1.loc.frm, hA1.loc.rbp, hA1.loc.blk, fun _ ↦ hw, hA1.loc.zero⟩, hA1.rbx, hA1.r14, hA1.r15⟩
  -- The frame's 16 bytes are zeroed.
  have z39 : (∀ i < 8, findWrite 0 (32 + i) lf.S.mem = some (.lit 0, i)) →
      c1.st.data.dmem.get? (frameOf m0 80 + BitVec.ofNat 64 (32 + 7)) = some 0 := fun hw ↦ by
    have hw : WordAt c1.st.data.dmem (frameOf m0 80 + BitVec.ofNat 64 32) 8 0 :=
      written hh.1 ha (r := 0) (o := 32) (n := 8) (b := frameOf m0 80) (sz := 88) rfl (by decide) (v := .lit 0) hw
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ frame_own hk (by omega)
    rw [← addr_add]
    exact byte_zero hw (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- No name.
    exact cont c1 h1 (ha.pc.trans hh.2.2) (up (by decide +kernel) (hat 8 false (by decide +kernel) id))
  · -- An empty name.
    exact from50 hs hK h1 hk hT hR hI hp (up (by decide +kernel) (hat 8 false (by decide +kernel) id))
      (ha.pc.trans hh.2.2) (z39 (by decide +kernel)) cont
  -- The copy of the name.
  have hA1 := up (by decide +kernel) (hat 0 false (by decide +kernel) id)
  have hz1 := z39 (by decide +kernel)
  obtain ⟨hpc1, hret1⟩ := hA1.loc.frm.callPc hk h1 ha hh.2.2
  have hnp : np ≠ 0#64 := by
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 8 8) (.load 4 8 8)) (.lit 0)).eval
      (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 50)).toBitVec c.st.data) = false := hh.2.1.2.1
    rw [eq64, and64, lnp] at hc
    exact of_decide_eq_false hc
  obtain ⟨hn1, hnw, hro⟩ := hI.bytes hnp
  have hsub : (BitVec.ofNat 64 nl - 1#64).toNat = nl - 1 := by
    rw [BitVec.toNat_sub_of_le (by show 1 ≤ (BitVec.ofNat 64 nl).toNat; rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    rfl
  have lsub : (Sym.bin .sub .W64 (.load 4 16 8) (.lit 1)).eval
      (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 50)).toBitVec c.st.data) =
      BitVec.ofNat 64 nl - 1#64 := by
    rw [sub64, lnl]
    rfl
  have hn2 : nl - 1 ≠ 0 := fun h0 ↦ by
    have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 4 16 8) (.lit 1)) (.lit 0)).eval
      (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 50)).toBitVec c.st.data) = false := hh.2.1.1
    rw [eq64, lsub] at hc
    exact of_decide_eq_false hc (BitVec.eq_of_toNat_eq (hsub.trans h0))
  obtain ⟨n, hdx, hn⟩ : ∃ n, (reg c1.st.data .rdx).toNat = n ∧ 0 < n ∧ n ≤ 15 ∧ n ≤ nl := by
    refine ⟨_, rfl, ?_⟩
    rw [ha.reg hh.1 (r := .rdx) (v := .ite (.cmp .ult .W64 (.bin .sub .W64 (.load 4 16 8) (.lit 1)) (.lit 15))
      (.bin .sub .W64 (.load 4 16 8) (.lit 1)) (.lit 15)) rfl]
    have he : ∀ (C : SBool) (x y : Sym) (e : Env), (Sym.ite C x y).eval e = if C.eval e then x.eval e else y.eval e :=
      fun C x y e ↦ by simp only [Sym.eval]
    rw [he, lsub]
    have h15 : ((Sym.lit 15).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 50)).toBitVec
      c.st.data)).toNat = 15 := rfl
    have hc : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 4 16 8) (.lit 1)) (.lit 15)).eval
        (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 50)).toBitVec c.st.data) =
        decide (nl - 1 < 15) := by
      simp only [SBool.eval, CmpOp.apply, low_W64]
      rw [lsub]
      show decide ((BitVec.ofNat 64 nl - 1#64).toNat < 15) = _
      rw [hsub]
    rw [hc]
    by_cases hlt : nl - 1 < 15
    · rw [decide_eq_true hlt, ite_eq_left rfl, hsub]
      omega
    · rw [decide_eq_false hlt, ite_eq_right Bool.false_ne_true, h15]
      omega
  have h24 : (frameOf m0 80 + BitVec.ofNat 64 24).toNat = (frameOf m0 80).toNat + 24 := toNat_add_of_lt (by omega)
  have hin : ∀ q, InWords [(frameOf m0 80 + BitVec.ofNat 64 24, n)] q →
      ∃ i < n, q.toNat = (frameOf m0 80).toNat + (24 + i) :=
    fun q ⟨r, hr, hq⟩ ↦ by
      obtain rfl := List.mem_singleton.mp hr
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      have hi : i < n := hi
      exact ⟨i, hi, by rw [addr_add, toNat_add_of_lt (by omega)]⟩
  refine h1.memcpy hs hK hT (hA1.loc.stk hk) hpc1 (a := frameOf m0 80 + BitVec.ofNat 64 24) (b := np) (n := n)
    (ha.reg hh.1 (r := .rdi) (v := .ptr 0 24) rfl) ((ha.reg hh.1 (r := .rsi) (v := .load 4 8 8) rfl).trans (lnp _)) hdx
    hn.1 (by unfold NoWrap; omega) (by unfold NoWrap at hnw ⊢; omega)
    (fun i hi ↦ by rw [addr_add]; exact frame_own hk (by omega)) (fun i hi hq ↦ ?_) (fun i hi ↦ hro i (by omega))
    fun c2 h2 hd ↦ ?_
  · have hr : (rspOf c1.st.data).toNat = (frameOf m0 80).toNat := by
      rw [hA1.loc.frm.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [scratchRet_iff (by omega) (by omega), addr_add, toNat_add_of_lt (by omega)] at hq
    omega
  refine from50 hs hK h2 hk hT hR hI hp (hA1.back hk hR (Nat.le_refl _) hd fun q hq ↦ ?_) (hd.pc.trans hret1) ?_ cont
  · obtain ⟨i, hi, he⟩ := hin q hq
    omega
  · refine (hd.same _ (frame_own hk (by decide)) (frame_off hk hA1.loc.frm.rsp (Nat.zero_le _) (by decide)
      (by omega)) fun hq ↦ ?_).trans hz1
    obtain ⟨i, hi, he⟩ := hin _ hq
    rw [toNat_add_of_lt (by omega)] at he
    omega

end

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {c : OneThread Nat}
  {B k x0 : Nat} {tb arg t cl np : BitVec 64} {nl : Nat} {Post : OneThread Nat → Prop} {m0 : MachineData}
  {key : Option (BitVec 64)}

/-! ## The end -/

/-- **From the name set to the closure's call**: the reference is dropped and the block freed. -/
theorem to_shim (hs : Setting rt Pk H I M0) (hS : Shares H t) (h : Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 2 key) c)
    (hk : Stk M m0 (80 + B)) (hT : rt.budget ≤ B) (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t))
    (hI : Img H.ro d1 t np nl) (hp : NativeRustcX64.Placed code k) (hA : At M B m0 tb arg t cl true 8 c.st.data)
    (hpc : c.st.pc = Host.addrOf (k + 57)) (hal : t.toNat % 8 = 0) (hgt : ∀ q, InRange t 8 q → GotApart q 1)
    (hap : Apart t 8 (addrOf dtorsKeyLabel) 8) (hkn : NoWrap (addrOf dtorsKeyLabel) 8) (ha0 : arg ≠ 0#64)
    (hlive : (arg, 24) ∈ σ1.live)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 (fun q ↦ M q ∧ ¬ InRange arg 24 q) (Know d1 x0 t 1 key) c' →
      c'.st.pc = Kraken.label! startCallLabel → reg c'.st.data .rdi = cl →
      Stk (fun q ↦ M q ∧ ¬ InRange arg 24 q) c'.st.data B → rspOf c'.st.data = rspOf m0 - BitVec.ofNat 64 80 →
      WordAt c'.st.data.dmem (curC tb) 8 (t + 16#64).toNat →
      (∀ q, M q → ¬ InRange arg 24 q → ¬ scratch m0 (80 + B) q → ¬ InWords (ws tb arg) q →
        c'.st.data.dmem.get? q = m0.dmem.get? q) → Runs rt Pk tb H I (Counted t) Post c') :
    Runs rt Pk tb H I (Counted t) Post c := by
  have hle := hk.le
  have htop := hk.top
  have hf := frame_toNat hk
  have ht := noWrap_aligned hal
  have z0 : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a ↦ BitVec.add_zero a
  have m1 : (arg, 24) ∈ ws tb arg := by simp [ws]
  refine hA.run hs hS.stable h hk hR hI hp (j := 0) w57 (by decide +kernel) hpc fun lf hlf s hh c1 h1 ha hv _ ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hL1 : Loc M B m0 tb arg t cl true false 8 c1.st.data :=
    hA.loc.walk hk h hs hR hh.1 ha hv (by decide +kernel) (by decide +kernel) id id
  have rbx1 : reg c1.st.data .rbx = arg := (ha.reg hh.1 (r := .rbx) (v := .ptr 1 0) rfl).trans (z0 _)
  have r121 : reg c1.st.data .r12 = addrOf startVtableLabel :=
    (ha.reg hh.1 (r := .r12) (v := .ptr 5 0) rfl).trans (z0 _)
  have r141 : reg c1.st.data .r14 = cl :=
    (ha.reg hh.1 (r := .r14) (v := .load 1 8 8) rfl).trans (load_reg rfl (hA.loc.blk (8, 8) (by simp [blkW])))
  have r151 : reg c1.st.data .r15 = t := (ha.reg hh.1 (r := .r15) (v := .ptr 4 (-16)) rfl).trans (t16 t)
  -- The reference is dropped.
  refine h1.count hs hp (i := 60) (r := .r15) (off := 0) (inc := false) (a := t) (by decide +kernel)
    (ha.pc.trans hh.2.2) (r151.trans (z0 _).symm) hal (fun q hq ↦ (hS.atom q).mpr (.inl hq)) hgt
    (K' := Know d1 x0 t 1 key) hS.stable
    (fun x d hx ↦ ⟨_, hx.count, by have := hx.le; omega, fun _ ↦ Nat.le_add_left _ _⟩)
    (fun x d d' n hx hw hw' hso ↦ ?_) (hS.guar_count hap ht hkn) fun c2 h2 hnx hzf _ ↦ ?_
  · have hn : n = x + 2 := hw.2.symm.trans hx.count.2
    subst hn
    exact hx.count_put (by decide) hap ht hkn hw' hso
  have hL2 := hL1.next hk hR hnx List.not_mem_nil List.not_mem_nil
  have hr2 : ∀ r, reg c2.st.data r = reg c1.st.data r := fun r ↦ hnx.regs r List.not_mem_nil
  refine h2.body hs hS.stable hk hR hp (vars := fun _ ↦ tb) (j := 67) w61 (by decide +kernel) hnx.pc
    (st_match h2 hk hR hI hL2.blk ⟨hL2.frm.rsp, hL2.rbp, ((hr2 _).trans rbx1).trans (z0 _).symm,
      ((hr2 _).trans r121).trans (z0 _).symm, trivial⟩) fun lf hlf s hh3 c3 h3 ha3 hv3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  case inr =>
    -- The count is not `0`.
    have hc : (!c2.st.data.status.zf) = false := hh3.2.1.1
    rw [hzf] at hc
    cases hc
  have hL3 : Loc M B m0 tb arg t cl true false 0 c3.st.data :=
    hL2.walk hk h2 hs hR hh3.1 ha3 hv3 (by decide +kernel) (by decide +kernel) id id
  obtain ⟨hpc3, hret3⟩ := hL3.frm.callPc hk h3 ha3 hh3.2.2
  -- The block is freed.
  refine h3.free hs hS.stable hT (hL3.stk hk) hpc3 (a := arg) (n := 24)
    ((ha3.reg hh3.1 (r := .rdi) (v := .ptr 1 0) rfl).trans (z0 _)) ha0 (by decide)
    (hR.wrap (arg, 24) (List.mem_append_left _ m1)).1 hlive (hR.own (arg, 24) m1) fun c4 h4 hd ↦ ?_
  have hoff : ∀ q, scratchRet m0 (80 + B) q → ¬ InRange arg 24 q := fun q hq h' ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off h'
    exact hR.off (arg, 24) m1 i hi hq
  have hk' : Stk (fun q ↦ M q ∧ ¬ InRange arg 24 q) m0 (80 + B) :=
    ⟨hle, htop, hk.align, fun q hq ↦ ⟨hk.own q hq, hoff q hq⟩⟩
  have hpw := List.pairwise_cons.mp hR.apart
  have hR' : Ranges H (fun q ↦ M q ∧ ¬ InRange arg 24 q) m0 (80 + B) [(curC tb, 8), (idC tb, 8)]
      [(addrOf startVtableLabel, 32)] := by
    refine ⟨fun r hr i hi ↦ ⟨hR.own r (List.mem_cons_of_mem _ hr) i hi, ?_⟩,
      fun r hr ↦ hR.off r (List.mem_cons_of_mem _ hr), hpw.2, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hw := (hR.wrap r (List.mem_append_left _ (List.mem_cons_of_mem _ hr))).1
      exact not_inRange_of_apart hw (hR.wrap (arg, 24) (List.mem_append_left _ m1)).1 (Or.symm (hpw.1 r hr))
        (inRange_at hw hi)
    · obtain rfl := List.mem_singleton.mp hr
      exact hR.ro (addrOf startVtableLabel, 32) (by simp [rs])
    · rcases List.mem_append.mp hr with hr | hr
      · exact hR.wrap r (List.mem_append_left _ (List.mem_cons_of_mem _ hr))
      · obtain rfl := List.mem_singleton.mp hr
        exact hR.wrap (addrOf startVtableLabel, 32) (List.mem_append_right _ (by simp [rs]))
  have hoffc : ∀ r ∈ [(curC tb, 8), (idC tb, 8)], ∀ i < r.2, ¬ scratch c3.st.data B (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi hq ↦ hR'.off r hr i hi (scr_ret hle htop (scr_sub hk hL3.frm.rsp hq))
  have hnil : ∀ q, ¬ InWords ([] : List (BitVec 64 × Nat)) q := fun q ↦ no_vs (P := fun _ ↦ False) q
  have hF4 : Frm (fun q ↦ M q ∧ ¬ InRange arg 24 q) 80 B [(curC tb, 8), (idC tb, 8)] [] m0 8 c4.st.data := by
    refine ⟨?_, fun p hp ↦ (hL3.frm.saved p hp).of_agree fun i hi ↦ ?_, fun q hq a1 a2 ↦
      (hd.same q hq (fun h' ↦ a1 (scr_sub hk hL3.frm.rsp h')) (hnil q)).trans (hL3.frm.same q hq.1 a1 ?_)⟩
    · rw [hd.rsp, hL3.frm.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · obtain rfl := List.mem_singleton.mp hp
      have hi : i < 8 := hi
      rw [addr_add]
      exact hd.same _ (frame_own hk' (show 80 + i < 80 + 8 by omega))
        (frame_off hk hL3.frm.rsp (Nat.zero_le _) (show 80 + i < 80 + 8 by omega) (by omega)) (hnil _)
    · rintro ⟨r, hr, hin⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq.2 hin
      · exact a2 ⟨r, hr, hin⟩
  have cur4 : WordAt c4.st.data.dmem (curC tb + BitVec.ofNat 64 0) 8 (t + 16#64).toNat :=
    (hL3.cur rfl).of_agree fun i hi ↦ by
      rw [addr_add, Nat.zero_add]
      exact hd.same _ (hR'.own (curC tb, 8) (by simp) i hi) (hoffc (curC tb, 8) (by simp) i hi) (hnil _)
  have r124 : reg c4.st.data .r12 = addrOf startVtableLabel := (hd.saved .r12 rfl).trans
    ((ha3.reg hh3.1 (r := .r12) (v := .ptr 5 0) rfl).trans (z0 _))
  have r144 : reg c4.st.data .r14 = cl := (hd.saved .r14 rfl).trans
    ((ha3.reg hh3.1 (r := .r14) (v := .reg .r14) rfl).trans ((hr2 _).trans r141))
  have shim4 : WordAt c4.st.data.dmem (addrOf startVtableLabel + BitVec.ofNat 64 24) 8
      (Kraken.label! startCallLabel).toBitVec.toNat := hI.shim.of_agree fun i hi ↦ h4.ro _ (by
    rw [addr_add]
    exact hR'.ro (addrOf startVtableLabel, 32) (by simp) (24 + i) (show 24 + i < 32 by omega))
  refine h4.body hs hS.stable hk' hR' hp (vars := fun _ ↦ tb) (j := 69) w67 (by decide +kernel) (hd.pc.trans hret3)
    (body_match rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hF4.rsp, r124.trans (z0 _).symm, trivial⟩ trivial trivial
      ⟨shim4, trivial⟩ trivial) fun lf hlf s hh5 c5 h5 ha5 hv5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hF5 := hF4.walk hk' h4 hs hR' (o' := 0) hh5.1 ha5 hv5 (by decide +kernel) (by decide +kernel)
  have cur5 := hv5.word hh5.1 (body_wf (vars := fun _ ↦ tb) hs h4 hk' hR') (r := 1) (o := 0) (n := 8) rfl
    (Nat.le_refl (0 + 8)) (by decide +kernel) (by decide +kernel) (fun i hi ↦ by
      rw [Nat.zero_add]
      exact hR'.own (curC tb, 8) (by simp) i hi) cur4
  refine cont c5 h5 (hF5.callPc hk' h5 ha5 hh5.2.2).1 ((ha5.reg hh5.1 (r := .rdi) (v := .reg .r14) rfl).trans r144) ?_
    (hF5.rsp.trans (BitVec.add_zero _)) ?_ fun q hq a1 a2 a3 ↦ hF5.same q ⟨hq, a1⟩ a2
      fun ⟨r, hr, hin⟩ ↦ a3 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  · have := hk'.call hF5.rsp (by decide) (by decide)
    rwa [Nat.zero_add] at this
  · rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at cur5

/-! ## The key -/

/-- **`pthread_setspecific`** from the body: the key is live, so EAX is `0`. -/
theorem set_key (hs : Setting rt Pk H I M0) (hS : Shares H t) {v : BitVec 64}
    (h : Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 2 (some v)) c) (hk : Stk M m0 (80 + B)) (hT : rt.budget ≤ B)
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t)) (hA : At M B m0 tb arg t cl false 0 c.st.data)
    (hpc : c.st.pc = Kraken.label! "pthread_setspecific") (hdi : reg c.st.data .rdi = v)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 2 (some v)) c' → c'.st.pc = retOf c.st.data →
      At M B m0 tb arg t cl false 8 c'.st.data → (reg c'.st.data .rax).setWidth 32 = 0 →
      Runs rt Pk tb H I (Counted t) Post c') : Runs rt Pk tb H I (Counted t) Post c :=
  h.setspecific hs hS.stable hT (hA.loc.stk hk) hpc hdi (h.know.key_word v rfl).1
    (fun _ _ hx ↦ (hx.key_word v rfl).2) fun c' h' hb hax ↦
      cont c' h' hb.pc (hA.back hk hR (Nat.le_refl _) hb.done no_vs) hax

/-- **From the load of `DTORS` to the key set.** -/
theorem from87 (hs : Setting rt Pk H I M0) (hS : Shares H t) {v : BitVec 64}
    (h : Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 2 (keyOf v)) c) (hk : Stk M m0 (80 + B)) (hT : 48 + rt.budget ≤ B)
    (hR : Ranges H M m0 (80 + B) (ws tb arg) (rs t)) (hI : Img H.ro d1 t np nl) (hp : NativeRustcX64.Placed code k)
    {kl : Nat}
    (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.LazyKeyInit.code kl) (hL : LazyKey.Img H.ro d1)
    (hD : LazyKey.KeyWord H.atom) (ht : NoWrap t 8) (hap : Apart t 8 (addrOf dtorsKeyLabel) 8)
    (hA : At M B m0 tb arg t cl false 8 c.st.data) (hpc : c.st.pc = Host.addrOf (k + 87))
    (hdi : reg c.st.data .rdi = v)
    (cont : ∀ w c', Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 2 (some w)) c' → c'.st.pc = Host.addrOf (k + 32) →
      At M B m0 tb arg t cl false 8 c'.st.data → Runs rt Pk tb H I (Counted t) Post c') :
    Runs rt Pk tb H I (Counted t) Post c := by
  have hkn : NoWrap (addrOf dtorsKeyLabel) 8 := noWrap_aligned hD.align
  have hTB : rt.budget ≤ B := by omega
  refine hA.run hs hS.stable h hk hR hI hp (j := 0) w87 (by decide +kernel) hpc fun lf hlf s hh c1 h1 ha hv hat ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The key is there.
    have hc : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0))).eval
      (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 0)).toBitVec c.st.data) = true := hh.2.1.1
    have hv0 : v ≠ 0#64 := fun h0 ↦ by
      rw [not_eval, eq64, and64, show (Sym.reg .rdi).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb)
        (Host.addrOf (k + 0)).toBitVec c.st.data) = v from hdi, h0] at hc
      cases hc
    rw [keyOf, ite_eq_right hv0] at h1
    have hdi1 : reg c1.st.data .rdi = v := (ha.reg hh.1 (r := .rdi) (v := .reg .rdi) rfl).trans hdi
    refine (hat 8 false (by decide +kernel) id).run hs hS.stable h1 hk hR hI hp (j := 30) w27 (by decide +kernel)
      (ha.pc.trans hh.2.2) fun lf hlf s hh2 c2 h2 ha2 _ hat2 ↦ ?_
    obtain rfl := List.mem_singleton.mp hlf
    have hA2 := hat2 0 false (by decide +kernel) id
    obtain ⟨hpc2, hret2⟩ := hA2.loc.frm.callPc hk h2 ha2 hh2.2.2
    refine set_key hs hS h2 hk hTB hR hA2 hpc2 ((ha2.reg hh2.1 (r := .rdi) (v := .reg .rdi) rfl).trans hdi1)
      fun c3 h3 hpc3 hA3 hax ↦ ?_
    refine hA3.run hs hS.stable h3 hk hR hI hp (j := 0) w30 (by decide +kernel) (hpc3.trans hret2)
      fun lf hlf s hh4 c4 h4 ha4 _ hat4 ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact (dead32 hh4.2.1.1 hax).elim
    · exact cont v c4 h4 (ha4.pc.trans hh4.2.2) (hat4 8 false (by decide +kernel) id)
  · -- No thread has made it yet.
    have hc : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0))).eval
      (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 0)).toBitVec c.st.data) = false := hh.2.1.1
    have hv0 : v = 0#64 := by
      rw [not_eval, eq64, and64, show (Sym.reg .rdi).eval (bodyEnv m0 80 (ws tb arg) (rs t) (fun _ ↦ tb)
        (Host.addrOf (k + 0)).toBitVec c.st.data) = v from hdi, Bool.not_eq_false'] at hc
      exact of_decide_eq_true hc
    rw [keyOf, ite_eq_left hv0] at h1
    refine (hat 8 false (by decide +kernel) id).run hs hS.stable h1 hk hR hI hp (j := 91) w89 (by decide +kernel)
      (ha.pc.trans hh.2.2) fun lf hlf s hh2 c2 h2 ha2 _ hat2 ↦ ?_
    obtain rfl := List.mem_singleton.mp hlf
    have hA2 := hat2 0 false (by decide +kernel) id
    obtain ⟨hpc2, hret2⟩ := hA2.loc.frm.callPc hk h2 ha2 hh2.2.2
    refine LazyKey.lazy_run hs hpl ((hA2.loc.stk hk).mono hT) hL hD (hS.keyStep hap ht hkn) h2
      (hpc2.trans (hpl.label (j := 0) rfl)) fun w c3 _ h3 hd ↦ ?_
    have hA3 := hA2.back hk hR hT ⟨hd.pc, hd.rsp, hd.saved, fun q a1 a2 _ ↦ hd.same q a1 a2⟩ no_vs
    refine hA3.run hs hS.stable h3 hk hR hI hp (j := 94) w91 (by decide +kernel) (hd.pc.trans hret2)
      fun lf hlf s hh4 c4 h4 ha4 _ hat4 ↦ ?_
    obtain rfl := List.mem_singleton.mp hlf
    have hA4 := hat4 0 false (by decide +kernel) id
    obtain ⟨hpc4, hret4⟩ := hA4.loc.frm.callPc hk h4 ha4 hh4.2.2
    refine set_key hs hS h4 hk hTB hR hA4 hpc4 ((ha4.reg hh4.1 (r := .rdi) (v := .reg .rax) rfl).trans hd.rax)
      fun c5 h5 hpc5 hA5 hax ↦ ?_
    refine hA5.run hs hS.stable h5 hk hR hI hp (j := 0) w94 (by decide +kernel) (hpc5.trans hret4)
      fun lf hlf s hh6 c6 h6 ha6 _ hat6 ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact cont w c6 h6 (ha6.pc.trans hh6.2.2) (hat6 8 false (by decide +kernel) id)
    · exact absurd hax (of_decide_eq_false (zero32.symm.trans hh6.2.1.1))

/-- **From the entry to the key set.** -/
theorem to_key (hs : Setting rt Pk H I M0) (hS : Shares H t) (h : Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 1 none) c)
    (hk : Stk M c.st.data (80 + B)) (hT : 48 + rt.budget ≤ B) (hR : Ranges H M c.st.data (80 + B) (ws tb arg) (rs t))
    (hI : Img H.ro d1 t np nl) (hp : NativeRustcX64.Placed code k) {kl : Nat}
    (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.LazyKeyInit.code kl) (hL : LazyKey.Img H.ro d1)
    (hD : LazyKey.KeyWord H.atom) (hal : t.toNat % 8 = 0) (hgt : ∀ q, InRange t 8 q → GotApart q 1)
    (hap : Apart t 8 (addrOf dtorsKeyLabel) 8)
    (hti : ∀ q, InRange (addrOf currentTlsIndexLabel) 16 q → H.ro q) (htn : NoWrap (addrOf currentTlsIndexLabel) 16)
    (ht0 : WordAt d1 (addrOf currentTlsIndexLabel + 8#64) 8 0)
    (hdi : reg c.st.data .rdi = arg) (hblk : Words c.st.data.dmem arg blkW (blkF t cl))
    (hcur : WordAt c.st.data.dmem (curC tb) 8 0) (hid : WordAt c.st.data.dmem (idC tb) 8 0)
    (hpc : c.st.pc = Host.addrOf (k + 0))
    (cont : ∀ w c', Ok rt Pk H I M0 σ1 d1 M (Know d1 x0 t 2 (some w)) c' → c'.st.pc = Host.addrOf (k + 32) →
      At M B c.st.data tb arg t cl false 8 c'.st.data → Runs rt Pk tb H I (Counted t) Post c') :
    Runs rt Pk tb H I (Counted t) Post c := by
  have ht := noWrap_aligned hal
  have hkn : NoWrap (addrOf dtorsKeyLabel) 8 := noWrap_aligned hD.align
  have z0 : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a ↦ BitVec.add_zero a
  refine h.body hs hS.stable hk hR hp (vars := fun _ ↦ tb) (j := 0) w0 (by decide +kernel) hpc
    (st_match h hk hR hI hblk ⟨frame_top.symm, hdi.trans (z0 _).symm, trivial⟩) fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hwf := body_wf (vars := fun _ ↦ tb) (ret := (Host.addrOf (k + 0)).toBitVec) hs h hk hR
  have hO : writesOk w0.S0 = true := by decide +kernel
  have cell : ∀ (r : Nat) (a : BitVec 64), (a, 8) ∈ ws tb arg →
      (bodyEnv c.st.data 80 (ws tb arg) (rs t) (fun _ ↦ tb) (Host.addrOf (k + 0)).toBitVec c.st.data).regions[r]? =
        some (a, 8) → misses w0.S0 r 0 8 = true → WordAt c.st.data.dmem a 8 0 →
      WordAt c1.st.data.dmem (a + BitVec.ofNat 64 0) 8 0 := fun r a hm hr hS hw ↦
    hv.word hh.1 hwf hr (Nat.le_refl (0 + 8)) hS hO (fun i hi ↦ by rw [Nat.zero_add]; exact hR.own _ hm i hi) (at0 hw)
  have hL1 : Loc M B c.st.data tb arg t cl false true 8 c1.st.data :=
    ⟨.entry hk h hs hR hh.1 ha hv hO (by decide +kernel), ha.reg hh.1 (r := .rbp) (v := .ptr 0 72) rfl,
      hv.words hh.1 hwf (r := 1) rfl (by decide +kernel) hO (hR.own (arg, 24) (by simp [ws])) hblk, nofun,
      fun _ ↦ ⟨cell 2 _ (by simp [ws]) rfl (by decide +kernel) hcur,
        cell 3 _ (by simp [ws]) rfl (by decide +kernel) hid⟩⟩
  have r151 : reg c1.st.data .r15 = t := (ha.reg hh.1 (r := .r15) (v := .ptr 4 (-16)) rfl).trans (t16 t)
  -- The reference is taken.
  refine h1.count hs hp (i := 9) (r := .r15) (off := 0) (inc := true) (a := t) (by decide +kernel)
    (ha.pc.trans hh.2.2) (r151.trans (z0 _).symm) hal (fun q hq ↦ (hS.atom q).mpr (.inl hq)) hgt
    (K' := Know d1 x0 t 2 none) hS.stable (fun x d hx ↦ ⟨_, hx.count, by have := hx.le; omega, nofun⟩)
    (fun x d d' n hx hw hw' hso ↦ ?_)
    (hS.guar_count hap ht hkn) fun c2 h2 hnx hzf hsf ↦ ?_
  · have hn : n = x + 1 := hw.2.symm.trans hx.count.2
    subst hn
    exact hx.count_put (by decide) hap ht hkn hw' hso
  have hL2 := hL1.next hk hR hnx List.not_mem_nil List.not_mem_nil
  have hr2 : ∀ r, reg c2.st.data r = reg c1.st.data r := fun r ↦ hnx.regs r List.not_mem_nil
  refine h2.body hs hS.stable hk hR hp (vars := fun _ ↦ tb) (j := 15) w10 (by decide +kernel) hnx.pc
    (st_match h2 hk hR hI hL2.blk ⟨hL2.frm.rsp, hL2.rbp,
      (hr2 _).trans (ha.reg hh.1 (r := .rdi) (v := .ptr 1 0) rfl), ((hr2 _).trans r151).trans (t16 t).symm, trivial⟩)
    fun lf hlf s hh3 c3 h3 ha3 hv3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The new count is positive.
    have hc : (!(c2.st.data.status.sf == c2.st.data.status.of) || c2.st.data.status.zf) = true := hh3.2.1.1
    rw [hsf, hzf] at hc
    simp at hc
  have hL3 : Loc M B c.st.data tb arg t cl false true 0 c3.st.data :=
    hL2.walk hk h2 hs hR hh3.1 ha3 hv3 (by decide +kernel) (by decide +kernel) id id
  obtain ⟨hpc3, hret3⟩ := hL3.frm.callPc hk h3 ha3 hh3.2.2
  refine h3.tls hs hS.stable (Nat.le_trans (Nat.le_add_left _ _) hT) (hL3.stk hk) hpc3
    (ha3.reg hh3.1 (r := .rdi) (v := .label currentTlsIndexLabel) rfl) hti htn ht0 fun c4 h4 hb hax ↦ ?_
  have hL4 := hL3.back hk hR (Nat.le_refl _) hb.done no_vs
  -- `ID` is set.
  have hm4 := st_match (ret := (Host.addrOf (k + 0)).toBitVec) h4 hk hR hI hL4.blk
    (regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0), (.r15, .ptr 4 (-16)), (.rax, .var 0)])
    ⟨hL4.frm.rsp, hL4.rbp, (hb.saved .rbx rfl).trans (ha3.reg hh3.1 (r := .rbx) (v := .ptr 1 0) rfl),
      (hb.saved .r15 rfl).trans (ha3.reg hh3.1 (r := .r15) (v := .ptr 4 (-16)) rfl),
      hax.trans (BitVec.add_zero _), trivial⟩
  refine h4.body hs hS.stable hk hR hp (vars := fun _ ↦ tb) (j := 0) (S := S15) w15 (by decide +kernel)
    (hb.pc.trans hret3) { hm4 with known := fun w hw i hi ↦ ?_ } fun lf hlf s hh5 c5 h5 ha5 hv5 ↦ ?_
  · rcases List.mem_append.mp (show w ∈ known ++ [⟨2, 0, 8, .lit 0⟩, ⟨3, 0, 8, .lit 0⟩] from hw) with hw | hw
    · exact hm4.known w hw i hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact (hL4.zero rfl).1.bytes i hi
      · exact (hL4.zero rfl).2.bytes i hi
  obtain rfl := List.mem_singleton.mp hlf
  have hA5 : At M B c.st.data tb arg t cl false 8 c5.st.data :=
    ⟨hL4.walk hk h4 hs hR hh5.1 ha5 hv5 (by decide +kernel) (by decide +kernel) id nofun,
      (ha5.reg hh5.1 (r := .rbx) (v := .ptr 1 0) rfl).trans (z0 _), ha5.reg hh5.1 (r := .r14) (v := .var 0) rfl,
      (ha5.reg hh5.1 (r := .r15) (v := .ptr 4 (-16)) rfl).trans (t16 t)⟩
  -- `DTORS` is read.
  refine h5.loadWord hs hp (i := 86) (r := .rdi) (l := dtorsKeyLabel) (by decide +kernel) (ha5.pc.trans hh5.2.2)
    hD.align hD.atom hD.got hS.stable (K' := fun v ↦ Know d1 x0 t 2 (keyOf v)) (fun _ ↦ hS.stable)
    (fun x d v hx hw ↦ ?_)
    fun v c6 h6 hnx6 hdi6 ↦ ?_
  · refine ⟨hx.pos, hx.count, hx.le, hx.key_mapped, fun v' hv' ↦ ?_, hx.since⟩
    by_cases h0 : v = 0#64
    · rw [keyOf, ite_eq_left h0] at hv'
      cases hv'
    · rw [keyOf, ite_eq_right h0] at hv'
      cases hv'
      exact ⟨h0, hw⟩
  · have hr6 : ∀ r, r ≠ .rdi → reg c6.st.data r = reg c5.st.data r := fun r hr ↦
      hnx6.regs r fun h' ↦ hr (List.mem_singleton.mp h')
    exact from87 hs hS h6 hk hT hR hI hp hpl hL hD ht hap
      ⟨hA5.loc.next hk hR hnx6 (by simp) (by simp), (hr6 _ (by decide)).trans hA5.rbx,
        (hr6 _ (by decide)).trans hA5.r14, (hr6 _ (by decide)).trans hA5.r15⟩ hnx6.pc hdi6 cont

end

end

end ProverAsm.Runtime.Worker.Start
