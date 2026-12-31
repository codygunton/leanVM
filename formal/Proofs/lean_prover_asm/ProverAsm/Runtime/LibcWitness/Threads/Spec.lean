module

public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
public meta import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
public import ProverAsm.Runtime.LibcWitness.Threads.Code
public meta import ProverAsm.Runtime.LibcWitness.Threads.Code
public import ProverAsm.Runtime.X64.EnvLookup.Closure
public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Runtime.X64.PoolInit.TurnTestWalks
import NativeRustcProverX64.Transcript.Proof.SampleInv
import ProverAsm.Runtime.X64.PoolInit.Kit
import ProverAsm.Heavy

/-!
# The premises on the thread functions can be met

On each host that places the witness's thread functions (`threadsCode`), for each runtime and each stack:

- `spawnLibc_threads`: `SpawnLibc`, the seven functions besides `pthread_create`;
- `spawnLibc_refusing`: `SpawnLibc` for the library whose `pthread_attr_init` refuses, with `noAttrs`: no attributes are ever initialized;
- `create_refuses`: `PthreadCreateSpec`, by its case of a refusal: **no thread is ever made**, and the premise on the start routine is
  not used;
- `getenv_unset`: `GetenvUnsetSpec` at each variable, from the witness's `getenv`.

`refAttrs` is what this library keeps of the attributes: their first word is the size. It knows no joinable handle.

**What this shows**: these premises are satisfiable. It says nothing of a library that makes a thread, nor of glibc.
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.X64.PoolInit (walk_df same_of_covers wordAt_leaf hole_walk apart_of_inRange covers)
open ProverAsm.Runtime.X64.EnvLookup.Closure (GetenvUnsetSpec)

set_option Elab.async false

@[expose] public section

/-- **The attributes of the witness's library**: the word at their start is the size. No thread was ever made. -/
def refAttrs : Attrs where
  Init d a := ∃ n, WordAt d a 8 n
  Size d a n := WordAt d a 8 n
  init_of_size _ _ n h := ⟨n, h⟩
  init_frame _ _ _ := fun ⟨n, h⟩ he ↦ ⟨n, h.of_agree fun i hi ↦ he i (Nat.lt_of_lt_of_le hi (by decide))⟩
  size_frame _ _ _ _ h he := h.of_agree fun i hi ↦ he i (Nat.lt_of_lt_of_le hi (by decide))
  Joinable _ _ _ := False
  join_frame _ _ _ _ h _ := h

/-- **The attributes of a library that refuses them**: none are ever initialized, and no thread was ever made. -/
def noAttrs : Attrs where
  Init _ _ := False
  Size _ _ _ := False
  init_of_size _ _ _ h := h
  init_frame _ _ _ h _ := h
  size_frame _ _ _ _ h _ := h
  Joinable _ _ _ := False
  join_frame _ _ _ _ h _ := h

/-- A leaf function's entry: region `0` the return address. -/
def retS : SState := init [8] [(.rsp, .ptr 0 0)]
/-- The same with the word at RDI, region `1`. -/
def outS : SState := init [8, 8] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

sym_walk wInit := run attrInitCode [] [] 0 outS
sym_walk wRefuse := run attrRefuseCode [] [] 0 retS
sym_walk wStack := run attrStackCode [] [] 0 outS
sym_walk wDestroy := run attrDestroyCode [] [] 0 retS
sym_walk wConf := run sysconfCode [] [] 0 retS
sym_walk wSym := run dlsymCode [] [] 0 retS
sym_walk wMin := run minStackCode [] [] 0 retS
sym_walk wCreate := run createCode [] [] 0 retS
sym_walk wEnv := run getenvCode [] [] 0 retS

end

public section

variable [Host] {rt : Runtime} {S k : Nat} {σ : RtState}

/-- **A leaf function runs to its return**, its registers and memory as the walk says. -/
theorem leaf_run {code : List Directive} (hp : NativeRustcX64.Placed code k) {S0 Sy : SState} {cs : List (SBool × Bool)}
    (hw : run code [] [] 0 S0 = some [⟨cs, Sy, .ret (.load 0 0 8)⟩]) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hsv : ∀ r, calleeSaved r = true → Sy.reg r = some (.reg r)) {m : MachineData} (hst : StackOk m S) {env : Env} (hwf : env.WFRo)
    (hb : env.base 0 = rspOf m) (hd : env.mem0 = m.dmem) (hg : ∀ r, env.regs r = reg m r) (hm : Match env S0 m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64) ∧ Match env Sy st.data ∧
      Saved m st.data ∧ st.data.df = m.df) ⟨m, Host.addrOf (k + 0)⟩ := by
  refine (walk_df hp hw hwf (by
    intro lf hlf
    obtain rfl := List.mem_singleton.mp hlf
    trivial) rfl hm).mono fun st ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  refine ⟨⟨(show st.pc = Int64.ofBitVec (env.load 0 0 8) from hh.2.2).trans
    (NativeRustcProverX64.Transcript.Sample.load_retOf (fun i ↦ by rw [hb, Nat.zero_add]) (fun i _ ↦ by rw [hd]) fun i hi ↦ ?_), ?_⟩,
    hh.1, ⟨fun r hr ↦ (hh.1.regs _ _ (hsv r hr)).trans (hg r), hd ▸ hh.1.kept_ro hwf⟩, hdf⟩
  · have h := (stackOk_zero hst).2.2 i (by omega)
    rwa [BitVec.sub_zero] at h
  · refine (hh.1.regs _ _ hrsp).trans ?_
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [hb]
    rfl

/-- **The library's return**: the runtime's state stays, at most the caller's bytes `G` changed. -/
theorem lib_ret {G : BitVec 64 → Prop} {m m' : MachineData} (hpre : LibPre rt S σ m) (hs : Saved m m') (hdf : m'.df = m.df)
    (hw : SameOutside m.dmem m'.dmem G) (hG : ∀ q, G q → ¬ σ.own q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) (hh : HoleKept m m') : LibRet rt S σ σ G m m' :=
  ⟨rtPost_frame hpre.1 hs hs.2 (rt.inv_frame _ _ _ hpre.1.2.1 fun q hq ↦ hw q fun h ↦ hG q h hq)
    (fun q hq ↦ hw q fun h ↦ hq (.inr (.inr (.inl h)))) hg, fun _ h ↦ .inl h, rfl, hh, hdf.trans hpre.2.1⟩

omit [Host] in
/-- The registers that a leaf function keeps. -/
theorem keeps {Sy : SState} (h : (([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all fun r ↦ Sy.reg r == some (.reg r)) = true) :
    ∀ r, calleeSaved r = true → Sy.reg r = some (.reg r) := fun r hr ↦ by
  have hm : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
    cases r <;> first | exact absurd hr (by decide) | simp
  exact beq_iff_eq.mp (List.all_eq_true.mp h r hm)

/-- **A function that only returns a constant.** -/
theorem const_run {code : List Directive} (hp : NativeRustcX64.Placed code k) {Sy : SState} {cs : List (SBool × Bool)} {v : Nat}
    (hw : run code [] [] 0 retS = some [⟨cs, Sy, .ret (.load 0 0 8)⟩]) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hk : (([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all fun r ↦ Sy.reg r == some (.reg r)) = true)
    (hmem : Sy.mem = []) (hv : Sy.reg .rax = some (.lit v)) {m : MachineData} (hpre : LibPre rt S σ m) {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → ¬ σ.own q) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LibRet rt S σ σ G m st.data ∧
      st.data.dmem = m.dmem ∧ reg st.data .rax = BitVec.ofNat 64 v) ⟨m, Host.addrOf (k + 0)⟩ := by
  have h0 := stackOk_zero hpre.1.1
  let env : Env := Env.ofMachine m [(rspOf m, 8)]
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ by
    have h := h0.2.2 i (by omega)
    rwa [BitVec.sub_zero] at h, h0.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  refine (leaf_run hp hw hrsp (keeps hk) hpre.1.1 hwf rfl rfl (fun _ ↦ rfl) (match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf m = rspOf m + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial)).mono
    fun st ⟨⟨h1, h2⟩, h3, h4, h5⟩ ↦ ?_
  have hd : st.data.dmem = m.dmem := h3.dmem_eq_ro hwf hmem
  exact ⟨h1, h2, lib_ret hpre h4 h5 (fun q _ ↦ by rw [hd]) hG hg (hole_walk h3 hwf rfl), hd, h3.regs _ _ hv⟩

/-- **A function that writes the word at RDI**, the first of the attributes, and returns `0`. -/
theorem attr_run {code : List Directive} (hp : NativeRustcX64.Placed code k) {Sy : SState} {cs : List (SBool × Bool)} {v : Sym}
    (hw : run code [] [] 0 outS = some [⟨cs, Sy, .ret (.load 0 0 8)⟩]) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hk : (([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all fun r ↦ Sy.reg r == some (.reg r)) = true)
    (hmem : Sy.mem = [⟨1, 0, 8, v⟩]) (hv : Sy.reg .rax = some (.lit 0)) {m : MachineData} (hpre : AttrPre rt S σ m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      LibRet rt S σ σ (InRange (reg m .rdi) attrBytes) m st.data ∧ reg st.data .rax = 0#64 ∧
      WordAt st.data.dmem (reg m .rdi) 8 (v.eval (Env.ofMachine m [(rspOf m, 8), (reg m .rdi, 8)])).toNat)
      ⟨m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hpre, ⟨ha1, ha2, ha3⟩, ha4, -⟩ := hpre
  have h0 := stackOk_zero hpre.1.1
  have h56 : attrBytes = 56 := rfl
  have hn8 : NoWrap (reg m .rdi) 8 := by unfold NoWrap at ha2 ⊢; omega
  have hr8 : NoWrap (rspOf m) 8 := h0.2.1
  have hsub : ∀ q, InRange (reg m .rdi) 8 q → InRange (reg m .rdi) attrBytes q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hoff : ∀ q, InRange (reg m .rdi) attrBytes q → ¬ σ.own q ∧ ¬ scratchRet m S q := fun q hq ↦ by
    have e : q = reg m .rdi + BitVec.ofNat 64 (q - reg m .rdi).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    exact ha3 _ hq
  let env : Env := Env.ofMachine m [(rspOf m, 8), (reg m .rdi, 8)]
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ by
      have h := h0.2.2 i (by omega)
      rwa [BitVec.sub_zero] at h, hr8⟩, ⟨fun i hi ↦ ha1 i (by omega), hn8⟩, trivial⟩ (List.pairwise_pair.mpr
    (apart_of_inRange (show 0 < 8 by decide) (show 0 < 8 by decide) hr8 hn8 fun q hq hq' ↦ (hoff q (hsub q hq')).2 (by
      have h1 := hpre.1.1.1
      have h2 := hpre.1.1.2.1
      refine (ProverX64V3Clmul.KeccakGkr.scratchRet_iff h1 h2).2 ?_
      have := (Sym.inRange_iff hr8).1 hq
      omega)))).toWFRo
  refine (leaf_run hp hw hrsp (keeps hk) hpre.1.1 hwf rfl rfl (fun _ ↦ rfl) (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
    show rspOf m = rspOf m + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], by
    show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial)).mono
    fun st ⟨⟨h1, h2⟩, h3, h4, h5⟩ ↦ ?_
  refine ⟨h1, h2, lib_ret hpre h4 h5 (fun q hq ↦ same_of_covers h3 hwf (L := [(1, 0, 8)]) (by rw [hmem]; rfl) q
    fun ⟨x, hx, hin⟩ ↦ hq ?_) (fun q hq ↦ (hoff q hq).1) (fun l hl i hi hq ↦ ha4 l hl i hi hq) (hole_walk h3 hwf rfl), h3.regs _ _ hv, ?_⟩
  · obtain rfl := List.mem_singleton.mp hx
    have e : InRange (reg m .rdi + BitVec.ofNat 64 0) 8 q := hin
    rw [BitVec.add_zero] at e
    exact hsub q e
  · have h := wordAt_leaf h3 (r := 1) (o := 0) (w := 8) (x := (v.eval env).toNat) (v := v) (b := reg m .rdi) (n := 8) rfl
      (by decide) (by decide) (BitVec.isLt _) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by
        rw [hmem]
        intro i hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rwa [BitVec.add_zero] at h

/-- **The seven functions meet their contracts.** `pthread_detach`'s asks for a joinable handle, and this library makes none: it holds whatever the code is. -/
theorem spawnLibc_threads {k1 k2 k3 k5 k6 k7 : Nat} (h1 : NativeRustcX64.Placed attrInitCode k1)
    (h2 : NativeRustcX64.Placed attrStackCode k2) (h3 : NativeRustcX64.Placed attrDestroyCode k3)
    (h5 : NativeRustcX64.Placed sysconfCode k5)
    (h6 : NativeRustcX64.Placed dlsymCode k6) (h7 : NativeRustcX64.Placed minStackCode k7) : SpawnLibc rt refAttrs S where
  attrInit σ m hm := by
    rw [show Kraken.label! "pthread_attr_init" = Host.addrOf (k1 + 0) from h1.label (j := 0) rfl]
    exact (attr_run h1 wInit rfl rfl rfl rfl hm).mono fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, fun _ ↦ ⟨_, e⟩⟩
  attrStack σ m hm := by
    rw [show Kraken.label! "pthread_attr_setstacksize" = Host.addrOf (k2 + 0) from h2.label (j := 0) rfl]
    exact (attr_run h2 wStack rfl rfl rfl rfl hm.1).mono fun st ⟨a, b, c, d, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, .inl ⟨by rw [d]; rfl, e⟩⟩
  attrDestroy σ m hm := by
    rw [show Kraken.label! "pthread_attr_destroy" = Host.addrOf (k3 + 0) from h3.label (j := 0) rfl]
    exact (const_run h3 wDestroy rfl rfl rfl rfl hm.1.1 (G := InRange (reg m .rdi) attrBytes) (fun q hq ↦ by
      have h := (hm.1.2.1.2.2 (q - reg m .rdi).toNat hq).1
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h) hm.1.2.2.1).mono
      fun st ⟨a, b, c, _⟩ ↦ ⟨a, b, σ, c, fun _ h ↦ h⟩
  detach σ m hm := hm.2.elim
  sysconf σ m hm := by
    rw [show Kraken.label! "sysconf" = Host.addrOf (k5 + 0) from h5.label (j := 0) rfl]
    exact (const_run h5 wConf rfl rfl rfl rfl hm.1 (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, 12, by decide, by rw [e]; rfl⟩
  dlsym σ m hm := by
    rw [show Kraken.label! "dlsym" = Host.addrOf (k6 + 0) from h6.label (j := 0) rfl]
    exact (const_run h6 wSym rfl rfl rfl rfl hm.1 (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, .inl e⟩
  minStack _ σ m hm := by
    rw [show Kraken.label! minStackFnLabel = Host.addrOf (k7 + 0) from h7.label (j := 0) rfl]
    exact (const_run h7 wMin rfl rfl rfl rfl hm (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, by rw [e]; decide⟩

/-- **The seven functions of the library that refuses attributes meet their contracts**: the functions that take initialized attributes are never
called. -/
theorem spawnLibc_refusing {k1 k5 k6 k7 : Nat} (h1 : NativeRustcX64.Placed attrRefuseCode k1) (h5 : NativeRustcX64.Placed sysconfCode k5)
    (h6 : NativeRustcX64.Placed dlsymCode k6) (h7 : NativeRustcX64.Placed minStackCode k7) : SpawnLibc rt noAttrs S where
  attrInit σ m hm := by
    rw [show Kraken.label! "pthread_attr_init" = Host.addrOf (k1 + 0) from h1.label (j := 0) rfl]
    exact (const_run h1 wRefuse rfl rfl rfl rfl hm.1 (G := InRange (reg m .rdi) attrBytes) (fun q hq ↦ by
      have h := (hm.2.1.2.2 (q - reg m .rdi).toNat hq).1
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h) hm.2.2.1).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, fun h ↦ absurd h (by rw [e]; decide)⟩
  attrStack _ _ hm := hm.2.elim
  attrDestroy _ _ hm := hm.2.elim
  detach _ _ hm := hm.2.elim
  sysconf σ m hm := by
    rw [show Kraken.label! "sysconf" = Host.addrOf (k5 + 0) from h5.label (j := 0) rfl]
    exact (const_run h5 wConf rfl rfl rfl rfl hm.1 (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, 12, by decide, by rw [e]; rfl⟩
  dlsym σ m hm := by
    rw [show Kraken.label! "dlsym" = Host.addrOf (k6 + 0) from h6.label (j := 0) rfl]
    exact (const_run h6 wSym rfl rfl rfl rfl hm.1 (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, .inl e⟩
  minStack _ σ m hm := by
    rw [show Kraken.label! minStackFnLabel = Host.addrOf (k7 + 0) from h7.label (j := 0) rfl]
    exact (const_run h7 wMin rfl rfl rfl rfl hm (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
      fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c⟩, by rw [e]; decide⟩

/-- **`pthread_create` refuses**: its contract holds, for each start routine, and no thread is made. -/
theorem create_refuses {E : MachineState → Prop} {K : PthreadKeys} {A : Attrs} {Sw lib off : Nat} {start : Int64}
    (hp : NativeRustcX64.Placed createCode k) : PthreadCreateSpec E rt K A S Sw lib off start := by
  intro P Eff _ _ σ n m hm
  obtain ⟨h1, h2, h3, -, -, h6, -, h8, -⟩ := hm
  rw [show Kraken.label! "pthread_create" = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (const_run hp wCreate rfl rfl rfl rfl ⟨h1, h2, h3⟩ (G := InRange (reg m .rdi) 8) (fun q hq ↦ (h8 q hq).1) h6).mono
    fun st ⟨a, b, c, _, e⟩ ↦ .inl ⟨a, b, c.2.2.2.2, c.2.2.2.1, .inl ⟨by rw [e]; decide, σ, c.1, c.2.1, c.2.2.1⟩⟩

/-- **No variable is set.** -/
theorem getenv_unset (hp : NativeRustcX64.Placed getenvCode k) (ks : List UInt8) : GetenvUnsetSpec ks rt S := by
  intro σ m hm
  rw [show Kraken.label! "getenv" = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact (const_run hp wEnv rfl rfl rfl rfl ⟨hm.1, hm.2.1, hm.2.2.1⟩ (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono
    fun st ⟨a, b, c, _, e⟩ ↦ ⟨a, b, ⟨σ, c.1, c.2.2.1, c.2.2.2.1⟩, c.2.2.2.2, e⟩

end

#guard_axioms spawnLibc_threads
#guard_axioms spawnLibc_refusing
#guard_axioms create_refuses
#guard_axioms getenv_unset

end ProverAsm.Runtime.LibcWitness.Threads
