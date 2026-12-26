module

public import ProverAsm.Runtime.X64.Worker.Frame
public import ProverAsm.Runtime.X64.Worker.LazyKeyWalks
public meta import ProverAsm.Runtime.X64.Worker.LazyKeyWalks
import all Kraken.X64.Semantics

/-!
# `LazyKey::lazy_init` in a new thread's steps

`lazy_init` makes a key (`pthread_key_create`, twice if the first is `0`) and stores it in `DTORS` with a `lock cmpxchg`
if no other thread has stored one; otherwise it deletes its own and takes the other's. Either way it returns the nonzero
key that `DTORS` then holds (`lazy_run`), which the others do not change (`Stable (K' v)`).

The walks are in this module, because no other can read the states that `sym_walk` defines.
-/

namespace ProverAsm.Runtime.Worker.LazyKey

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Runtime.LazyKeyInit (code jumpTargets)

@[expose] public section

/-- The frame: 48 bytes below the entry's RSP. -/
abbrev fr (m0 : MachineData) : BitVec 64 := rspOf m0 - 48#64

/-- The words the code only reads. -/
def rds [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf dtors + 8#64, 8), (gotAddr "pthread_key_create", 8), (gotAddr "pthread_key_delete", 8)]

/-- The environment of a walk from `m`. -/
def envAt [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m ((fr m0, 56) :: rds) (fun _ ↦ 0) ret with roRegions := [1, 2, 3] }

/-- **The image's words that `lazy_init` reads**, in the memory `d1`: the destructor's address after the key, and the
two functions' GOT slots; all read-only for the thread, none wrapping around. -/
structure Img [Kraken.Labels] (ro : BitVec 64 → Prop) (d1 : DataMem) : Prop where
  wrap : ∀ r ∈ rds, NoWrap r.1 r.2
  ro : ∀ r ∈ rds, ∀ i < r.2, ro (r.1 + BitVec.ofNat 64 i)
  create : WordAt d1 (gotAddr "pthread_key_create") 8 (Kraken.label! "pthread_key_create").toBitVec.toNat
  delete : WordAt d1 (gotAddr "pthread_key_delete") 8 (Kraken.label! "pthread_key_delete").toBitVec.toNat

/-- **The state in the body**, at a cut with RSP at the frame's offset `o`: RBP, the registers the code does not touch,
the caller's RBX and RBP and the return address in the frame; the thread's bytes off the frame as at the entry. -/
structure Mid (M : BitVec 64 → Prop) (B : Nat) (m0 : MachineData) (o : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = fr m0 + BitVec.ofNat 64 o
  rbp : reg m .rbp = fr m0 + 40#64
  keep : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → reg m r = reg m0 r
  w32 : WordAt m.dmem (fr m0 + BitVec.ofNat 64 32) 8 (reg m0 .rbx).toNat
  w40 : WordAt m.dmem (fr m0 + BitVec.ofNat 64 40) 8 (reg m0 .rbp).toNat
  w48 : WordAt m.dmem (fr m0 + BitVec.ofNat 64 48) 8 (retOf m0).toBitVec.toNat
  same : ∀ q, M q → ¬ scratch m0 (48 + B) q → m.dmem.get? q = m0.dmem.get? q

/-- A leaf in the body: RSP at `o`, RBP and the untouched registers in place, writes only in the frame's locals. -/
def midOk (o : Nat) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 o) && S.reg .rbp == some (.ptr 0 40) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun r ↦ S.reg r == some (.reg r)) &&
    S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 32)

/-- The state at a return: the frame popped, RBX and RBP reloaded, nothing written. -/
def backOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 56) && S.reg .rbp == some (.load 0 40 8) && S.reg .rbx == some (.load 0 32 8) &&
    [Reg64.r12, .r13, .r14, .r15].all (fun r ↦ S.reg r == some (.reg r)) && S.mem.isEmpty

/-- The registers but RAX. -/
def rest : List Reg64 := [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The `lock cmpxchg` of RDI into `DTORS`, in the symbolic executor. -/
def keyOk : Bool :=
  match cmpxchgAt code 30 keyS with
  | some (St, Sf, b, x, n) =>
    x == .label dtors && n == 8 && b == .cmp .eq .W64 (.reg .rax) (.load 0 0 8) &&
      St.mem == [⟨0, 0, 8, .reg .rdi⟩] && Sf.mem == [] && St.flags.zf == some (.lit true) &&
      Sf.flags.zf == some (.lit false) && Sf.reg .rax == some (.load 0 0 8) &&
      rest.all (fun r ↦ St.reg r == some (.reg r)) && rest.all fun r ↦ Sf.reg r == some (.reg r)
  | none => false

/-- **The word `DTORS`** in the hand: a shared word, aligned, off the runtime's GOT slots. -/
structure KeyWord [Kraken.Labels] (atom : BitVec 64 → Prop) : Prop where
  atom : ∀ q, InRange (addrOf dtors) 8 q → atom q
  got : ∀ q, InRange (addrOf dtors) 8 q → GotApart q 1
  align : (addrOf dtors).toNat % 8 = 0

/-- **What `lazy_init` tells of `DTORS`**: before it `K`, after it `K' v`, the word holding the key `v ≠ 0`: put there
now, or by another thread before. -/
structure KeyStep [Kraken.Labels] {X : Type} (H : Hand X) (J K : X → DataMem → Prop)
    (K' : BitVec 64 → X → DataMem → Prop) : Prop where
  before : Stable H J K
  after : ∀ v, Stable H J (K' v)
  put : ∀ x d d' v, K x d → v ≠ 0 → (WordAt d (addrOf dtors) 8 0 ∨ WordAt d (addrOf dtors) 8 v.toNat) →
    WordAt d' (addrOf dtors) 8 v.toNat → SameOutside d d' (InRange (addrOf dtors) 8) → K' v x d'
  guar : ∀ d d' (v : BitVec 64), v ≠ 0 → (WordAt d (addrOf dtors) 8 0 ∨ WordAt d (addrOf dtors) 8 v.toNat) →
    WordAt d' (addrOf dtors) 8 v.toNat → SameOutside d d' (InRange (addrOf dtors) 8) → H.guar d d'

/-- The leaves' form: a call returns to `j`, and the writes are in the frame. -/
def leavesOk (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ writesOk lf.S && match lf.stop with
    | .call _ i => i == j
    | .callAt _ _ => false
    | _ => true

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 entryS
sym_walk w9 := run code jumpTargets cuts 9 bodyS
sym_walk w18 := run code jumpTargets cuts 18 bodyS
sym_walk w23 := run code jumpTargets cuts 23 bodyS
sym_walk w31 := run code jumpTargets cuts 31 bodyS
sym_walk w34 := run code jumpTargets cuts 34 bodyS

public section

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {B k : Nat} {tb : BitVec 64} {Post : OneThread X → Prop} {m0 : MachineData}

omit [Host] in
theorem fr_toNat (hk : Stk M m0 (48 + B)) : (fr m0).toNat = (rspOf m0).toNat - 48 :=
  toNat_sub_of_le (S := 48) (by have := hk.le; omega)

omit [Host] in
theorem fr_own (hk : Stk M m0 (48 + B)) {i : Nat} (hi : i < 56) : M (fr m0 + BitVec.ofNat 64 i) := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := fr_toNat hk
  refine hk.own _ ?_
  rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
  omega

/-- The environment of a walk is well formed. -/
theorem env_wf (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hk : Stk M m0 (48 + rt.budget))
    (hi : Img H.ro d1)
    {ret : BitVec 64} : (envAt m0 c.st.data ret).WFRo := by
  have h2 := hk.top
  have hf := fr_toNat hk
  have hfn : NoWrap (fr m0) 56 := by unfold NoWrap; omega
  have h8 : ∀ r ∈ (rds : List (BitVec 64 × Nat)), r.2 = 8 := fun r hr ↦ by
    simp only [rds, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  refine wfRo_split [(fr m0, 56)] rds rfl rfl (fun r hr ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun i hi ↦ (h.mem _ (.inl (fr_own hk hi))).1, hfn⟩
    · exact ⟨fun i hi' ↦ (h.mem _ (.inr (.inl (hi.ro r hr i hi')))).1, hi.wrap r hr⟩
  · rw [List.mem_singleton] at hw
    subst hw
    refine apart_of_off (show 0 < 56 by decide) (by rw [h8 r hr]; decide) hfn (hi.wrap r hr) fun i hi' hq ↦ ?_
    obtain ⟨j, hj, hp⟩ := inRange_off hq
    exact (hs.ro _ (h.sub _ (fr_own hk hi'))).1 (hp ▸ hi.ro r hr j hj)

/-- A walk's state holds. -/
theorem cut_match (h : Ok rt Pk H I M0 σ1 d1 M K c) (hi : Img H.ro d1) {ret : BitVec 64} {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun p ↦ c.st.data.regs.get64 p.1 = p.2.eval (envAt m0 c.st.data ret)) regs) :
    Match (envAt m0 c.st.data ret) (st regs) c.st.data := by
  have hw : ∀ (l : Label), (gotAddr l, 8) ∈ (rds : List (BitVec 64 × Nat)) →
      WordAt d1 (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat → ∀ i < 8,
        c.st.data.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i) :=
    fun l hl h1 ↦ by
      refine WordAt.bytes ?_
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact h1.of_agree fun i hi' ↦ h.ro _ (hi.ro _ hl i hi')
  exact { match_ofMachine_ro (m := c.st.data) (ro := [1, 2, 3]) (sregions := [56, 8, 8, 8])
      (regions := (fr m0, 56) :: rds) (vars := fun _ ↦ 0) (ret := ret)
      (labels := [(gotLabel "pthread_key_create", 2), (gotLabel "pthread_key_delete", 3)])
      ⟨rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, rfl, trivial⟩ (bounds := []) trivial
      (aliases := [(.label dtors, 1, -8)]) ⟨by
        show addrOf dtors = addrOf dtors + 8#64 + BitVec.ofInt 64 (-8)
        rw [BitVec.add_assoc]
        exact (BitVec.add_zero _).symm, trivial⟩ with
    known := fun w hw' ↦ by
      have hw' : w ∈ ([⟨2, 0, 8, .label "pthread_key_create"⟩, ⟨3, 0, 8, .label "pthread_key_delete"⟩] : List Write) :=
        hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact hw "pthread_key_create" (by simp [rds]) hi.create
      · exact hw "pthread_key_delete" (by simp [rds]) hi.delete }

omit [Host] in
/-- A frame byte from `8` on is off a call's stack. -/
theorem fr_off (hk : Stk M m0 (48 + B)) {i j : Nat} (hi : i < 56) (hj : i ≤ j) {m : MachineData}
    (hr : rspOf m = fr m0 + BitVec.ofNat 64 i) (hj' : j < 56) : ¬ scratch m B (fr m0 + BitVec.ofNat 64 j) := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := fr_toNat hk
  have hr' : (rspOf m).toNat = (fr m0).toNat + i := by rw [hr, toNat_add_of_lt (by omega)]
  rw [scratch_iff (by omega), toNat_add_of_lt (by omega)]
  omega

/-- **A walk in the body**: to each leaf, with the state in the body there. -/
theorem body_walk (hs : Setting rt Pk H I M0) (hK : Stable H J K) (hp : NativeRustcX64.Placed code k)
    (hk : Stk M m0 (48 + rt.budget))
    (hi : Img H.ro d1) (h : Ok rt Pk H I M0 σ1 d1 M K c) {i j o : Nat} {cs : List Nat} {lv : List Leaf}
    {regs : List (Reg64 × Sym)} (hw : run code jumpTargets cs i (st regs) = some lv) (hlv : leavesOk j lv = true)
    (hr : AllOf (fun p ↦ c.st.data.regs.get64 p.1 =
      p.2.eval (envAt m0 c.st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hpc : c.st.pc = Host.addrOf (k + i)) (hM : i ≠ 0 → Mid M rt.budget m0 o c.st.data)
    (cont : ∀ lf ∈ lv, ∀ s, lf.Holds (envAt m0 c.st.data (Host.addrOf (k + j)).toBitVec) k s →
      SameOutside c.st.data.dmem s.data.dmem (Written (envAt m0 c.st.data (Host.addrOf (k + j)).toBitVec) lf.S) →
      ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → c'.keys = c.keys →
      (∀ o', midOk o' lf.S = true → i ≠ 0 → Mid M rt.budget m0 o' c'.st.data) → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hf := fr_toNat hk
  have h1 := hk.le
  have h2 := hk.top
  rw [leavesOk, List.all_eq_true] at hlv
  refine h.walkK hs hK hp hw (env_wf hs h hk hi) (fun lf hlf ↦ ?_) hpc (cut_match h hi hr) rfl
    (fun r b n hb i' hi' ↦ ?_)
    (fun lf hlf ↦ ?_) fun lf hlf s hh hso c' hc' ha hky ↦ cont lf hlf s hh hso c' hc' ha hky fun o' ho' h0 ↦ ?_
  · have := hlv lf hlf
    rw [Bool.and_eq_true] at this
    obtain ⟨cs, S, stop⟩ := lf
    cases stop with
    | call l i' =>
      have e : i' = j := beq_iff_eq.mp this.2
      subst e
      rfl
    | callAt t i' => exact absurd this.2 Bool.false_ne_true
    | _ => exact trivial
  · rcases r with _ | r
    · cases hb
      exact ⟨.inl (fr_own hk hi'), fun _ ↦ fr_own hk hi'⟩
    · have hb' : (rds : List (BitVec 64 × Nat))[r]? = some (b, n) := hb
      have hlt := (List.getElem?_eq_some_iff.mp hb').1
      refine ⟨.inr (hi.ro _ (List.mem_of_getElem? hb') i' hi'), fun hr' ↦ absurd ?_ hr'⟩
      show r + 1 ∈ [1, 2, 3]
      simp only [rds, List.length_cons, List.length_nil] at hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  · have := hlv lf hlf
    rw [Bool.and_eq_true] at this
    exact this.1
  · -- The state in the body at the leaf.
    have hM := hM h0
    simp only [midOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ho'
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := ho'
    have hr' : ∀ r, c'.st.data.regs.get64 r = s.data.regs.get64 r := fun r ↦ by rw [ha.regs]
    have hoff : ∀ q, Written (envAt m0 c.st.data (Host.addrOf (k + j)).toBitVec) lf.S q →
        (fr m0).toNat ≤ q.toNat ∧ q.toNat < (fr m0).toNat + 32 := fun q ⟨w, hw', b, sz, hb, h7, h8⟩ ↦ by
      obtain ⟨h9, h10⟩ := h6 w hw'
      rw [h9] at hb
      cases hb
      omega
    have word : ∀ (a : Nat) (v : Nat), 32 ≤ a → a + 8 ≤ 56 → WordAt c.st.data.dmem (fr m0 + BitVec.ofNat 64 a) 8 v →
        WordAt c'.st.data.dmem (fr m0 + BitVec.ofNat 64 a) 8 v := fun a v h7 h8 hw' ↦ by
      refine ha.word (hw'.of_agree fun x hx ↦ hso _ fun hq ↦ ?_) fun x hx ↦ ?_
      · have := hoff _ hq
        rw [addr_add, toNat_add_of_lt (by omega)] at this
        omega
      · rw [addr_add]
        exact fr_own hk (by omega)
    refine ⟨?_, ?_, fun r hr'' ↦ ?_, word 32 _ (by decide) (by decide) hM.w32, word 40 _ (by decide) (by decide) hM.w40,
      word 48 _ (by decide) (by decide) hM.w48, fun q hq hq' ↦ ?_⟩
    · refine (hr' .rsp).trans ((hh.1.regs .rsp _ h3).trans ?_)
      show fr m0 + BitVec.ofInt 64 (o' : Int) = _
      rw [BitVec.ofInt_natCast]
    · exact (hr' .rbp).trans (hh.1.regs .rbp _ h4)
    · refine (hr' r).trans ((hh.1.regs r _ (h5 r (by rcases hr'' with rfl | rfl | rfl | rfl <;> simp))).trans ?_)
      exact hM.keep r hr''
    · refine (ha.mem q hq).trans ((hso q fun hw' ↦ hq' ?_).trans (hM.same q hq hq'))
      have := hoff q hw'
      rw [scratch_iff h1]
      omega

/-- **After a library call** from the body, which wrote at most the locals below `32`: RSP is `8` above. -/
theorem Mid.lib (h : Ok rt Pk H I M0 σ1 d1 M K c) (hk : Stk M m0 (48 + rt.budget)) (hM : Mid M rt.budget m0 0 c.st.data)
    {W : BitVec 64 → Prop} {Q : MachineData → MachineData → Prop} {s : MachineState} {c' : OneThread X}
    (hW : ∀ q, W q → (fr m0).toNat ≤ q.toNat ∧ q.toNat < (fr m0).toNat + 32)
    (hr : RetOf (LibPost rt rt.budget c.rt W Q) c.st.data s) (ha : After M s c') : Mid M rt.budget m0 8 c'.st.data := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := fr_toNat hk
  have hsv : ∀ r, calleeSaved r = true → c'.st.data.regs.get64 r = c.st.data.regs.get64 r := fun r hr' ↦ by
    obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := hr
    rw [ha.regs]
    exact hp.1.1 r hr'
  have hsc : ∀ q, scratch c.st.data rt.budget q → scratch m0 (48 + rt.budget) q ∧ q.toNat < (fr m0).toNat := fun q hq
      ↦ by
    have hr' : (rspOf c.st.data).toNat = (fr m0).toNat := by
      rw [hM.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [scratch_iff (by omega)] at hq
    rw [scratch_iff h1]
    omega
  have word : ∀ (a : Nat) (v : Nat), 32 ≤ a → a + 8 ≤ 56 → WordAt c.st.data.dmem (fr m0 + BitVec.ofNat 64 a) 8 v →
      WordAt c'.st.data.dmem (fr m0 + BitVec.ofNat 64 a) 8 v := fun a v h7 h8 hw' ↦ by
    have hn : ∀ x < 8, (fr m0 + BitVec.ofNat 64 a + BitVec.ofNat 64 x).toNat = (fr m0).toNat + (a + x) := fun x hx ↦ by
      rw [addr_add, toNat_add_of_lt (by omega)]
    have hm : ∀ x < 8, M (fr m0 + BitVec.ofNat 64 a + BitVec.ofNat 64 x) := fun x hx ↦ by
      rw [addr_add]
      exact fr_own hk (by omega)
    refine ha.word (hw'.of_agree fun x hx ↦ lib_get h hr (.inl (hm x hx)) (fun hq ↦ ?_) fun hq ↦ ?_) hm
    · have := (hsc _ hq).2
      rw [hn x hx] at this
      omega
    · have := hW _ hq
      rw [hn x hx] at this
      omega
  refine ⟨?_, (hsv .rbp rfl).trans hM.rbp, fun r hr' ↦ (hsv r ?_).trans (hM.keep r hr'),
    word 32 _ (by decide) (by decide) hM.w32, word 40 _ (by decide) (by decide) hM.w40,
    word 48 _ (by decide) (by decide) hM.w48, fun q hq hq' ↦ ?_⟩
  · show c'.st.data.regs.get64 .rsp = _
    rw [ha.regs]
    refine hr.2.1.trans ?_
    rw [hM.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rcases hr' with rfl | rfl | rfl | rfl <;> rfl
  · refine (ha.mem q hq).trans ((lib_get h hr (.inl hq) (fun h' ↦ hq' (hsc q h').1) fun h' ↦ hq' ?_).trans
      (hM.same q hq hq'))
    have := hW q h'
    rw [scratch_iff h1]
    omega

/-- **A pthread call from the body**: at a leaf that calls `l`, with `B` bytes of the thread's stack. -/
theorem body_pthread (hs : Setting rt Pk H I M0) (hK : Stable H J K) (hk : Stk M m0 (48 + rt.budget))
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hM : Mid M rt.budget m0 0 c.st.data) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → (fr m0).toNat ≤ q.toNat ∧ q.toNat < (fr m0).toNat + 32)
    {Ret : RtState → RtState → MachineData → MachineData → Prop} {ks : MachineState → Nat → Prop}
    (hax : ∀ σ' m', Ret c.rt σ' c.st.data m' → (reg m' .rax).setWidth 32 = 0)
    (hks : ∀ σ' s, Ret c.rt σ' c.st.data s.data → ∀ n, ks s n →
      Pk.Live σ' s.data.dmem n ∧ (c.keys n ∨ ¬ Pk.Live c.rt c.st.data.dmem n))
    (hcall : ∀ post : MachineState → Prop, (∀ s, RetOf (CallPost rt rt.budget c.rt W Ret) c.st.data s → post s) →
      RtPre rt rt.budget c.rt c.st.data →
      (rspOf c.st.data).toNat % 16 = 8 → (∀ q, scratchRet c.st.data rt.budget q → M q) → (∀ q, W q → M q) →
      PthreadCallIn rt Pk (fun q ↦ M q ∨ H.ro q) M c.st post)
    (cont : ∀ s c', After M s c' → c'.keys = ks s → (∃ σ', Ret c.rt σ' c.st.data s.data) →
      Ok rt Pk H I M0 σ1 d1 M K c' → c'.st.pc = retOf c.st.data → Mid M rt.budget m0 8 c'.st.data →
      (reg c'.st.data .rax).setWidth 32 = 0 →
      (∀ r, calleeSaved r = true → reg c'.st.data r = reg c.st.data r) → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hf := fr_toNat hk
  have h1 := hk.le
  have h2 := hk.top
  have hrsp : rspOf c.st.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [hM.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨h3, h4, h5⟩ := hk.down hrsp (S := rt.budget) (by omega)
  have hWM : ∀ q, W q → M q := fun q hq ↦ by
    have := hW q hq
    refine hk.own q ?_
    rw [scratchRet_iff h1 h2]
    omega
  refine h.callK hs hK (S := rt.budget) (W := W) (Ret := Ret) (ks := ks)
    (fun post hpost ↦ .inr (.inr (.inl (hcall post hpost (h.rtPre hs h3 h4 h5) ?_ h5 hWM))))
    (fun q hq ↦ hq.elim (fun hq ↦ h5 q ?_) (hWM q)) hks fun s c' hr0 hc' ha hky ↦
    have hr : RetOf (LibPost rt rt.budget c.rt W fun _ m' ↦ (reg m' .rax).setWidth 32 = 0) c.st.data s :=
      ⟨hr0.1, hr0.2.1, hr0.2.2.lib fun σ' h' ↦ hax σ' _ h'⟩
    cont s c' ha hky (hr0.2.2.1.imp fun _ h' ↦ h'.2.2.2) hc' (ha.pc.trans hr.1) (hM.lib h hk hW hr ha) ?_ fun r hr' ↦ ?_
  · rw [hrsp, toNat_sub_of_le (by omega)]
    have := hk.align
    omega
  · rw [scratch_iff h3] at hq
    rw [scratchRet_iff h3 h4]
    omega
  · show (c'.st.data.regs.get64 .rax).setWidth 32 = 0
    rw [ha.regs]
    exact hr.2.2.2.2.1
  · obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := hr
    show c'.st.data.regs.get64 r = _
    rw [ha.regs]
    exact hp.1.1 r hr'

/-! ## The run -/

/-- The return address at a call, the other threads having run. -/
theorem ret_after {M' : BitVec 64 → Prop} {K1 : X → DataMem → Prop} {s : MachineState} {c' : OneThread X}
    (h' : Ok rt Pk H I M0 σ1 d1 M' K1 c') (ha : After M' s c') (hM : ∀ i < 8, M' (rspOf s.data + BitVec.ofNat 64 i)) :
    retOf c'.st.data = retOf s.data := by
  have hr : rspOf c'.st.data = rspOf s.data := by
    show c'.st.data.regs.get64 .rsp = _
    rw [ha.regs]
    rfl
  have hw : WordAt c'.st.data.dmem (rspOf s.data) 8 (wordOf c'.st.data.dmem (rspOf s.data) 8) :=
    wordAt_self fun i hi ↦ (h'.mem _ (.inl (hM i hi))).1
  have hw' : WordAt s.data.dmem (rspOf s.data) 8 (wordOf c'.st.data.dmem (rspOf s.data) 8) :=
    hw.of_agree fun i hi ↦ (ha.mem _ (hM i hi)).symm
  rw [retOf_eq_word, retOf_eq_word, hr, word_of_wordAt hw, word_of_wordAt hw']

/-- What the caller gets back: the key in RAX, its registers, its own bytes off the scratch stack. -/
structure Done (M : BitVec 64 → Prop) (B : Nat) (m0 : MachineData) (v : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  rax : reg st.data .rax = v
  saved : ∀ r, calleeSaved r = true → reg st.data r = reg m0 r
  same : ∀ q, M q → ¬ scratch m0 (48 + B) q → st.data.dmem.get? q = m0.dmem.get? q

/-- **A return** from the body. -/
theorem done_of (hM : Mid M B m0 8 c.st.data) {ret : BitVec 64} {cs : List (SBool × Bool)} {S : SState}
    {s : MachineState} {c' : OneThread X} {v : BitVec 64}
    (hh : (⟨cs, S, .ret (.load 0 48 8)⟩ : Leaf).Holds (envAt m0 c.st.data ret) k s) (hS : backOk S = true)
    (hso : SameOutside c.st.data.dmem s.data.dmem (Written (envAt m0 c.st.data ret) S)) (ha : After M s c')
    (hv : reg s.data .rax = v) : Done M B m0 v c'.st := by
  simp only [backOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at hS
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hS
  obtain ⟨hm, -, hpc⟩ := hh
  have hr' : ∀ r, c'.st.data.regs.get64 r = s.data.regs.get64 r := fun r ↦ by rw [ha.regs]
  refine ⟨?_, ?_, (hr' .rax).trans hv, fun r hr ↦ (hr' r).trans ?_, fun q hq hq' ↦ ?_⟩
  · rw [ha.pc, show s.pc = Int64.ofBitVec _ from hpc, load_reg rfl hM.w48]
    exact Int64.ofBitVec_toBitVec _
  · refine (hr' .rsp).trans ((hm.regs .rsp _ h1).trans ?_)
    show rspOf m0 - 48#64 + 56#64 = _
    bv_omega
  · have h6 : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 := by
      cases r <;> first | (cases hr; done) | simp
    rcases h6 with rfl | rfl | h6
    · exact (hm.regs .rbx _ h3).trans (load_reg rfl hM.w32)
    · exact (hm.regs .rbp _ h2).trans (load_reg rfl hM.w40)
    · exact (hm.regs r _ (h4 r (by rcases h6 with rfl | rfl | rfl | rfl <;> simp))).trans (hM.keep r h6)
  · refine (ha.mem q hq).trans ((hso q fun ⟨w, hw, _⟩ ↦ ?_).trans (hM.same q hq hq'))
    rw [h5] at hw
    cases hw

/-- A call leaf from the body, with the frame's word at RSP. -/
theorem call_pc (hk : Stk M m0 (48 + rt.budget)) {K1 : X → DataMem → Prop} {s : MachineState} {c' : OneThread X}
    (h' : Ok rt Pk H I M0 σ1 d1 M K1 c') (ha : After M s c') (hM : Mid M rt.budget m0 0 c'.st.data) {l : Label}
    {j : Nat}
    (hpc : s.pc = Kraken.label! l ∧ retOf s.data = Host.addrOf (k + j)) :
    c'.st.pc = Kraken.label! l ∧ retOf c'.st.data = Host.addrOf (k + j) := by
  refine ⟨ha.pc.trans hpc.1, (ret_after h' ha fun i hi ↦ ?_).trans hpc.2⟩
  have hr : rspOf s.data = fr m0 + BitVec.ofNat 64 0 := by
    rw [← hM.rsp]
    show _ = c'.st.data.regs.get64 .rsp
    rw [ha.regs]
    rfl
  rw [hr, addr_add]
  exact fr_own hk (by omega)

/-- `pthread_key_delete` from the body. -/
theorem delete_step (hs : Setting rt Pk H I M0) (hK : Stable H J K) (hk : Stk M m0 (48 + rt.budget))
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hM : Mid M rt.budget m0 0 c.st.data)
    (hpc : c.st.pc = Kraken.label! "pthread_key_delete") (hky : c.keys (keyArg c.st.data))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → (∀ n, c.keys n → n ≠ keyArg c.st.data → c'.keys n) →
      c'.st.pc = retOf c.st.data → Mid M rt.budget m0 8 c'.st.data →
      (reg c'.st.data .rax).setWidth 32 = 0 →
      (∀ r, calleeSaved r = true → reg c'.st.data r = reg c.st.data r) → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c :=
  body_pthread hs hK hk h hM (W := fun _ ↦ False)
    (Ret := fun σ σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ Pk.Keep (· = keyArg m) σ σ' m m')
    (ks := fun _ n ↦ c.keys n ∧ n ≠ keyArg c.st.data)
    (fun _ hq ↦ hq.elim) (fun _ _ hp ↦ hp.1) (fun _ _ hp n hn ↦ ⟨hp.2 n (h.keys n hn.1) hn.2, .inl hn.1⟩)
    (fun _ hpost hpre hal hst _ ↦ .inr (.inr (.inr (.inl ⟨rt.budget, c.rt, Nat.le_refl _, hpc, hpre, h.df, hal,
    h.keys _ hky,
      fun q hq ↦ ⟨.inl (hst q hq), hst q hq⟩, fun _ hq ↦ hq.elim, fun _ hq ↦ hq.elim, hpost⟩))))
    fun _ c' _ hk' _ hc' ↦ cont c' hc' fun _ h1 h2 ↦ by rw [hk']; exact ⟨h1, h2⟩

/-- `pthread_key_create` from the body, its result at the frame's offset `o`. -/
theorem create_step (hs : Setting rt Pk H I M0) (hK : Stable H J K) (hk : Stk M m0 (48 + rt.budget))
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hM : Mid M rt.budget m0 0 c.st.data)
    (hpc : c.st.pc = Kraken.label! "pthread_key_create") {o : Nat} (ho : 8 ≤ o) (ho' : o + 4 ≤ 32)
    (hrdi : reg c.st.data .rdi = fr m0 + BitVec.ofNat 64 o)
    (cont : ∀ c' n, Ok rt Pk H I M0 σ1 d1 M K c' → (∀ n', c.keys n' → c'.keys n') → c'.keys n → ¬ c.keys n →
      WordAt c'.st.data.dmem
      (fr m0 + BitVec.ofNat 64 o) 4 n → c'.st.pc = retOf c.st.data → Mid M rt.budget m0 8 c'.st.data →
      (reg c'.st.data .rax).setWidth 32 = 0 →
      (∀ r, calleeSaved r = true → reg c'.st.data r = reg c.st.data r) → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hf := fr_toNat hk
  have h1 := hk.le
  have h2 := hk.top
  have hn : (fr m0 + BitVec.ofNat 64 o).toNat = (fr m0).toNat + o := toNat_add_of_lt (by omega)
  have hnw : NoWrap (reg c.st.data .rdi) 4 := by
    rw [hrdi]
    unfold NoWrap
    omega
  have hin : ∀ q, InRange (reg c.st.data .rdi) 4 q → (fr m0).toNat + o ≤ q.toNat ∧ q.toNat < (fr m0).toNat + o + 4 :=
    fun q hq ↦ by
      rw [Sym.inRange_iff hnw, hrdi, hn] at hq
      exact hq
  have hown : ∀ q, InRange (reg c.st.data .rdi) 4 q → M q := fun q hq ↦ by
    have := hin q hq
    refine hk.own q ?_
    rw [scratchRet_iff h1 h2]
    omega
  have hr' : (rspOf c.st.data).toNat = (fr m0).toNat := by
    rw [hM.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine body_pthread hs hK hk h hM (W := InRange (reg c.st.data .rdi) 4)
    (Ret := fun σ σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ Pk.Keep (fun _ ↦ False) σ σ' m m' ∧
      ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ Pk.Live σ' m'.dmem n ∧ ¬ Pk.Live σ m.dmem n)
    (ks := fun s n ↦ c.keys n ∨ WordAt s.data.dmem (reg c.st.data .rdi) 4 n) (fun q hq ↦ ?_) (fun _ _ hp ↦ hp.1)
    (fun _ s hp n hn ↦ hn.elim (fun hn ↦ ⟨hp.2.1 n (h.keys n hn) fun h' ↦ h', .inl hn⟩) fun hw ↦ ?_)
    (fun _ hpost hpre hal hst hW ↦ .inr (.inr (.inr (.inr ⟨rt.budget, c.rt, Nat.le_refl _, hpc, hpre, h.df, hal,
      ⟨fun i hi ↦ (h.mem _ (.inl (hown _ (inRange_at hnw hi)))).1, hnw, fun l hl i hi hq ↦
        hs.got _ (h.sub _ (hown _ hq)) l hl i hi (by simp [InRange]), fun q hq ↦
        ⟨(h.mem _ (.inl (hown _ hq))).2, fun hq' ↦ ?_⟩⟩,
      fun q hq ↦ ⟨.inl (hst q hq), hst q hq⟩, fun _ hq ↦ hq.elim, hW, hpost⟩))))
    fun s c' ha hky ⟨σ', hp⟩ hc' ↦ ?_
  · have := hin q hq
    omega
  · obtain ⟨n', hw', hl, hnl⟩ := hp.2.2
    obtain rfl : n = n' := hw.2.symm.trans hw'.2
    exact ⟨hl, .inr hnl⟩
  · have := hin q hq
    rw [scratchRet_iff (by omega) (by omega)] at hq'
    omega
  · obtain ⟨n, hw, hl, hnl⟩ := hp.2.2
    refine cont c' n hc' (fun n' hn' ↦ by rw [hky]; exact .inl hn') (by rw [hky]; exact .inr hw)
      (fun hn ↦ hnl (h.keys n hn)) ?_
    rw [← hrdi]
    exact hw.of_agree fun i hi ↦ ha.mem _ (hown _ (inRange_at hnw hi))

omit [Host] in
/-- A 4-byte key in a register's low half. -/
theorem low_key {n : Nat} (h : n < 256 ^ 4) : ((BitVec.ofNat 64 n).setWidth 32).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **From the `lock cmpxchg`'s flags to the return**: RDI is the key if it was stored; if not, RAX is the other
thread's, and the own key is deleted. -/
theorem from31 (hs : Setting rt Pk H I M0) (hp : NativeRustcX64.Placed code k) (hk : Stk M m0 (48 + rt.budget))
    (hi : Img H.ro d1)
    (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hM : Mid M rt.budget m0 8 c.st.data)
    (hpc : c.st.pc = Host.addrOf (k + 31)) {v : BitVec 64}
    (hv : (c.st.data.status.zf = true ∧ reg c.st.data .rdi = v) ∨
      (c.st.data.status.zf = false ∧ reg c.st.data .rax = v))
    (hkx : c.st.data.status.zf = false → c.keys (keyArg c.st.data))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M rt.budget m0 v c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine body_walk hs hK hp hk hi h (j := 34) (o := 8) w31 (by decide +kernel) ⟨hM.rsp, hM.rbp, trivial⟩ hpc
    (fun _ ↦ hM) fun lf hlf s hh hso c' hc' ha hky hmid ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · refine cont c' hc' (done_of hM hh (by decide +kernel) hso ha ((hh.1.regs .rax (.reg .rdi) rfl).trans ?_))
    have hz : c.st.data.status.zf = true := hh.2.1.1
    exact hv.elim And.right fun h' ↦ absurd (h'.1.symm.trans hz) (by decide)
  rw [List.mem_singleton] at hlf
  subst hlf
  have hz : c.st.data.status.zf = false := hh.2.1.1
  have hv' : reg c.st.data .rax = v := hv.elim (fun h' ↦ absurd (h'.1.symm.trans hz) (by decide)) And.right
  have hM1 := hmid 0 (by decide +kernel) (by decide)
  have hpc1 := call_pc hk hc' ha hM1 hh.2.2
  have hb1 : reg c'.st.data .rbx = v := by
    show c'.st.data.regs.get64 .rbx = _
    rw [ha.regs]
    exact (hh.1.regs .rbx (.reg .rax) rfl).trans hv'
  have hrdi : reg c'.st.data .rdi = reg c.st.data .rdi := by
    show c'.st.data.regs.get64 .rdi = _
    rw [ha.regs]
    exact hh.1.regs .rdi (.reg .rdi) rfl
  refine delete_step hs hK hk hc' hM1 hpc1.1 (by rw [hky, keyArg, hrdi]; exact hkx hz) fun c2 h2 _ hpc2 hM2 hax hsv ↦ ?_
  refine body_walk hs hK hp hk hi h2 (j := 0) (o := 8) w34 (by decide +kernel) ⟨hM2.rsp, hM2.rbp, trivial⟩
    (hpc2.trans hpc1.2) (fun _ ↦ hM2) fun lf hlf s hh hso c' hc' ha _ _ ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (dead32 hh.2.1.1 hax).elim
  rw [List.mem_singleton] at hlf
  subst hlf
  exact cont c' hc' (done_of hM2 hh (by decide +kernel) hso ha
    ((hh.1.regs .rax (.reg .rbx) rfl).trans ((hsv .rbx rfl).trans hb1)))

/-! ## The atomic step -/

omit [Host] in
theorem mem_rest {r : Reg64} (hr : r ≠ .rax) : r ∈ rest := by
  cases r <;> first | exact absurd rfl hr | simp [rest]

omit [Host] in
/-- `keyOk`, taken apart: the states where the word was RAX (`St`) and where it was not (`Sf`). -/
theorem key_sym : ∃ St Sf, cmpxchgAt code 30 keyS =
      some (St, Sf, .cmp .eq .W64 (.reg .rax) (.load 0 0 8), .label dtors, 8) ∧
    St.mem = [⟨0, 0, 8, .reg .rdi⟩] ∧ Sf.mem = [] ∧ St.flags.zf = some (.lit true) ∧
    Sf.flags.zf = some (.lit false) ∧ Sf.reg .rax = some (.load 0 0 8) ∧
    (∀ r, r ≠ .rax → St.reg r = some (.reg r)) ∧ ∀ r, r ≠ .rax → Sf.reg r = some (.reg r) := by
  have h : keyOk = true := by decide +kernel
  unfold keyOk at h
  split at h
  · rename_i St Sf b x n he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    subst h1 h2 h3
    exact ⟨St, Sf, he, h4, h5, h6, h7, h8, fun r hr ↦ h9 r (mem_rest hr), fun r hr ↦ h10 r (mem_rest hr)⟩
  · cases h

/-- **The `lock cmpxchg`**, from directive `30` with the own key `x` in RDI: `DTORS` then holds `v`, the own key if the
word was `0`, and else the word it had. -/
theorem from30 (hs : Setting rt Pk H I M0) (hp : NativeRustcX64.Placed code k) (hk : Stk M m0 (48 + rt.budget))
    (hi : Img H.ro d1)
    (hD : KeyWord H.atom) {K' : BitVec 64 → X → DataMem → Prop} (hKS : KeyStep H J K K')
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hM : Mid M rt.budget m0 8 c.st.data) (hpc : c.st.pc = Host.addrOf (k + 30))
    (hax : reg c.st.data .rax = 0#64) {x : BitVec 64} (hdi : reg c.st.data .rdi = x) (hx : x ≠ 0#64)
    (hkx : c.keys (x.setWidth 32).toNat)
    (cont : ∀ v c', v ≠ 0#64 → Ok rt Pk H I M0 σ1 d1 M (K' v) c' → Done M rt.budget m0 v c'.st →
      Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hnw : NoWrap (addrOf dtors) 8 := by
    have h1 := hD.align
    have h2 := (addrOf dtors).isLt
    unfold NoWrap
    omega
  have hw0 : WordAt c.st.data.dmem (addrOf dtors) 8 (wordOf c.st.data.dmem (addrOf dtors) 8) :=
    wordAt_self fun i hi' ↦ hKS.before.mapped _ _ _ h.know (hD.atom _ (inRange_at hnw hi'))
  have hlt : wordOf c.st.data.dmem (addrOf dtors) 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  generalize wordOf c.st.data.dmem (addrOf dtors) 8 = n0 at hw0 hlt
  have hn0 : (BitVec.ofNat 64 n0).toNat = n0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, (n0 = 0 ∧ v = x) ∨ (n0 ≠ 0 ∧ v = BitVec.ofNat 64 n0) := by
    by_cases h0 : n0 = 0
    · exact ⟨x, .inl ⟨h0, rfl⟩⟩
    · exact ⟨_, .inr ⟨h0, rfl⟩⟩
  have hv0 : v ≠ 0#64 := by
    rcases hv with ⟨-, rfl⟩ | ⟨h0, rfl⟩
    · exact hx
    · exact fun h1 ↦ h0 (by rw [← hn0, h1]; rfl)
  have hbefore : WordAt c.st.data.dmem (addrOf dtors) 8 0 ∨ WordAt c.st.data.dmem (addrOf dtors) 8 v.toNat := by
    rcases hv with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact .inl hw0
    · exact .inr (by rw [hn0]; exact hw0)
  obtain ⟨St, Sf, he, h4, h5, h6, h7, h8, h9, h10⟩ := key_sym
  have hwf : (Env.ofMachine c.st.data [(addrOf dtors, 8)] (fun _ ↦ 0) 0).WFRo :=
    wfRo_split [(addrOf dtors, 8)] [] rfl rfl
      (fun r hr ↦ by
        rw [List.append_nil, List.mem_singleton] at hr
        subst hr
        exact ⟨hw0.1, hnw⟩) (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr
  have hm : Match (Env.ofMachine c.st.data [(addrOf dtors, 8)] (fun _ ↦ 0) 0) keyS c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ (bounds := []) trivial (aliases := []) trivial
  have hload : (Sym.load 0 0 8).eval (Env.ofMachine c.st.data [(addrOf dtors, 8)] (fun _ ↦ 0) 0) =
      BitVec.ofNat 64 n0 := load_eval (BitVec.add_zero _) hw0
  obtain ⟨hat, hst⟩ := cmpxchg_step hp he hwf hm hpc
  refine h.atomicK hs (hKS.after v) (a := (addrOf dtors, 8)) (fun a ha ↦ ?_) hat hD.atom hD.got
    (Q := fun s ↦ s.pc = Host.addrOf (k + 31) ∧ (∀ r, r ≠ .rax → reg s.data r = reg c.st.data r) ∧
      ((s.data.status.zf = true ∧ reg s.data .rdi = v) ∨ (s.data.status.zf = false ∧ reg s.data .rax = v ∧
        ∀ q, s.data.dmem.get? q = c.st.data.dmem.get? q)) ∧
      SameOutside c.st.data.dmem s.data.dmem (InRange (addrOf dtors) 8))
    (step1_mono hst fun s ⟨hor, hpc'⟩ ↦ ?_) fun s c' ⟨hpc', hrg, hvv, hso⟩ hc' ha hky ↦ ?_
  · rw [List.mem_singleton] at ha
    subst ha
    exact ⟨.inr (.inr (.inr rfl)), hD.align⟩
  · rcases hor with ⟨hmt, hb⟩ | ⟨hmf, hb⟩
    · -- The word was `0`: the own key is stored.
      have hz : (0#64 : BitVec 64) = BitVec.ofNat 64 n0 :=
        hax.symm.trans ((of_decide_eq_true (eq64.symm.trans hb)).trans hload)
      have h0 : n0 = 0 := by rw [← hn0, ← hz]; rfl
      have hvx : v = x := hv.elim And.right fun h' ↦ absurd h0 h'.1
      have hw := word_written hmt (r := 0) (o := 0) (n := 8) (b := addrOf dtors) (sz := 8) rfl (by decide)
        (v := .reg .rdi) (by rw [h4]; decide) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      have hw : WordAt s.data.dmem (addrOf dtors) 8 v.toNat := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
        rw [hvx, ← hdi]
        exact hw
      have hso : SameOutside c.st.data.dmem s.data.dmem (InRange (addrOf dtors) 8) := fun q hq ↦
        hmt.sameOutside_ro hwf q fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ hq (by
          rw [h4, List.mem_singleton] at hw'
          subst hw'
          cases hb'
          exact (Sym.inRange_iff hnw).mpr ⟨h1, h2⟩)
      exact ⟨⟨hpc', fun r hr ↦ hmt.regs r _ (h9 r hr), .inl ⟨hmt.flags.2.1 _ h6,
        ((hmt.regs .rdi _ (h9 .rdi (by decide))).trans hdi).trans hvx.symm⟩, hso⟩, hso, hmt.kept_ro hwf,
        (hmt.df.trans hm.df.symm).trans h.df, hKS.put _ _ _ v h.know hv0 hbefore hw hso,
        hKS.guar _ _ v hv0 hbefore hw hso⟩
    · -- Another thread's key is there: nothing is stored.
      have hne : n0 ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans hb) (hax.trans (by rw [hload, h0]))
      have hvn : v = BitVec.ofNat 64 n0 := hv.elim (fun h' ↦ absurd h'.1 hne) And.right
      have hall : ∀ q, s.data.dmem.get? q = c.st.data.dmem.get? q := fun q ↦
        hmf.sameOutside_ro hwf q fun ⟨w, hw', _⟩ ↦ by
          rw [h5] at hw'
          cases hw'
      have hw : WordAt s.data.dmem (addrOf dtors) 8 v.toNat := by
        rw [hvn, hn0]
        exact hw0.of_agree fun i _ ↦ hall _
      exact ⟨⟨hpc', fun r hr ↦ hmf.regs r _ (h10 r hr), .inr ⟨hmf.flags.2.1 _ h7,
        ((hmf.regs .rax _ h8).trans hload).trans hvn.symm, hall⟩, fun q _ ↦ hall q⟩, fun q _ ↦ hall q, hmf.kept_ro hwf,
        (hmf.df.trans hm.df.symm).trans h.df, hKS.put _ _ _ v h.know hv0 hbefore hw fun q _ ↦ hall q,
        hKS.guar _ _ v hv0 hbefore hw fun q _ ↦ hall q⟩
  · -- The state in the body after the access.
    have hby : ∀ q, M q → c'.st.data.dmem.get? q = c.st.data.dmem.get? q := fun q hq ↦
      (ha.mem q hq).trans (hso q fun h' ↦ (hs.ro q (h.sub q hq)).2 (hD.atom q h'))
    have hr' : ∀ r, r ≠ .rax → reg c'.st.data r = reg c.st.data r := fun r hr ↦ by
      show c'.st.data.regs.get64 r = _
      rw [ha.regs]
      exact hrg r hr
    have hz' : c'.st.data.status = s.data.status := by
      rw [ha.st]
    have word : ∀ (a n : Nat), a + 8 ≤ 56 → WordAt c.st.data.dmem (fr m0 + BitVec.ofNat 64 a) 8 n →
        WordAt c'.st.data.dmem (fr m0 + BitVec.ofNat 64 a) 8 n := fun a n ha' hw' ↦
      hw'.of_agree fun i hi' ↦ hby _ (by rw [addr_add]; exact fr_own hk (by omega))
    refine from31 hs hp hk hi (hKS.after v) hc' ⟨(hr' .rsp (by decide)).trans hM.rsp,
      (hr' .rbp (by decide)).trans hM.rbp, fun r hr ↦ (hr' r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans
        (hM.keep r hr), word 32 _ (by decide) hM.w32, word 40 _ (by decide) hM.w40, word 48 _ (by decide) hM.w48,
      fun q hq hq' ↦ (hby q hq).trans (hM.same q hq hq')⟩ (ha.pc.trans hpc') (v := v) ?_
      (fun hz ↦ by
        rw [keyArg, hr' .rdi (by decide), hdi]
        refine hky _ hkx fun hw' ↦ hw'.of_agree fun i _ ↦ ?_
        rcases hvv with ⟨hz1, -⟩ | ⟨-, -, hall⟩
        · exact absurd ((hz1.symm.trans (congrArg _ hz'.symm)).trans hz) (by decide)
        · exact (hall _).symm) fun c2 h2 hd ↦
      cont v c2 hv0 h2 hd
    rw [hz']
    show (_ ∧ c'.st.data.regs.get64 .rdi = v) ∨ (_ ∧ c'.st.data.regs.get64 .rax = v)
    rw [ha.regs]
    exact hvv.imp id fun h' ↦ ⟨h'.1, h'.2.1⟩

/-! ## The function -/

/-- **From the second `pthread_key_create`'s return**: the key `0` made first is deleted. -/
theorem from18 (hs : Setting rt Pk H I M0) (hp : NativeRustcX64.Placed code k) (hk : Stk M m0 (48 + rt.budget))
    (hi : Img H.ro d1)
    (hD : KeyWord H.atom) {K' : BitVec 64 → X → DataMem → Prop} (hKS : KeyStep H J K K')
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hM : Mid M rt.budget m0 8 c.st.data) (hpc : c.st.pc = Host.addrOf (k + 18))
    (hax : (reg c.st.data .rax).setWidth 32 = 0)
    (h0 : c.keys 0) {n : Nat} (hn : c.keys n) (hn0 : n ≠ 0)
    (hw : WordAt c.st.data.dmem (fr m0 + BitVec.ofNat 64 20) 4 n)
    (cont : ∀ v c', v ≠ 0#64 → Ok rt Pk H I M0 σ1 d1 M (K' v) c' → Done M rt.budget m0 v c'.st →
      Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine body_walk hs hKS.before hp hk hi h (j := 23) (o := 8) w18 (by decide +kernel) ⟨hM.rsp, hM.rbp, trivial⟩ hpc
    (fun _ ↦ hM) fun lf hlf s hh hso c1 h1 ha1 hky1 hmid ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (dead32 hh.2.1.1 hax).elim
  rw [List.mem_singleton] at hlf
  subst hlf
  have hM1 := hmid 0 (by decide +kernel) (by decide)
  have hpc1 := call_pc hk h1 ha1 hM1 hh.2.2
  have hlt : n < 256 ^ 4 := hw.2 ▸ wordOf_lt_pow _ _ 4
  have hrg1 : ∀ r, reg c1.st.data r = reg s.data r := fun r ↦ by
    show c1.st.data.regs.get64 r = _
    rw [ha1.regs]
  have harg : keyArg c1.st.data = 0 := by
    rw [keyArg, hrg1, show reg s.data .rdi = 0#64 from hh.1.regs .rdi (.lit 0) rfl]
    rfl
  have hb1 : reg c1.st.data .rbx = BitVec.ofNat 64 n :=
    (hrg1 .rbx).trans ((hh.1.regs .rbx (.load 0 20 4) rfl).trans (load_eval rfl hw))
  refine delete_step hs hKS.before hk h1 hM1 hpc1.1 (by rw [harg, hky1]; exact h0) fun c2 h2 hky2 hpc2 hM2 hax2 hsv ↦ ?_
  have hb2 : reg c2.st.data .rbx = BitVec.ofNat 64 n := (hsv .rbx rfl).trans hb1
  have hk2 : c2.keys n := hky2 n (hky1 ▸ hn) (harg ▸ hn0)
  refine body_walk hs hKS.before hp hk hi h2 (j := 0) (o := 8) w23 (by decide +kernel) ⟨hM2.rsp, hM2.rbp, trivial⟩
    (hpc2.trans hpc1.2) (fun _ ↦ hM2) fun lf hlf s hh hso c3 h3 ha3 hky3 hmid ↦ ?_
  have hrg : ∀ r, reg c3.st.data r = reg s.data r := fun r ↦ by
    show c3.st.data.regs.get64 r = _
    rw [ha3.regs]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (dead32 hh.2.1.1 hax2).elim
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- The second key is `0` as well: the first one was still live when it was made.
    have hz : (reg c2.st.data .rbx).setWidth 32 = 0#32 := of_decide_eq_true (zero32.symm.trans hh.2.1.1)
    rw [hb2] at hz
    exact absurd ((low_key hlt).symm.trans (congrArg BitVec.toNat hz)) hn0
  rw [List.mem_singleton] at hlf
  subst hlf
  have hne : (reg c2.st.data .rbx).setWidth 32 ≠ 0#32 := of_decide_eq_false (zero32.symm.trans hh.2.1.1)
  refine from30 hs hp hk hi hD hKS h3 (hmid 8 (by decide +kernel) (by decide)) (ha3.pc.trans hh.2.2)
    ((hrg .rax).trans (hh.1.regs .rax (.lit 0) rfl)) (x := ((reg c2.st.data .rbx).setWidth 32).setWidth 64)
    ((hrg .rdi).trans (hh.1.regs .rdi (.un .trunc .W32 (.reg .rbx)) rfl)) (fun h0 ↦ hne ?_) ?_ cont
  · have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at this
    exact BitVec.eq_of_toNat_eq this
  · have h4 : (((reg c2.st.data .rbx).setWidth 32).setWidth 64).setWidth 32 = (reg c2.st.data .rbx).setWidth 32 :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; omega)
    rw [h4, hb2, low_key hlt, hky3]
    exact hk2

/-- **`lazy_init`**, called with `48 + B` bytes of the thread's stack: it returns the nonzero key `v` that `DTORS` holds
from then on. If the first key is `0`, the second is not:
the first one is still live when the second is made. -/
theorem lazy_run (hs : Setting rt Pk H I M0) (hp : NativeRustcX64.Placed code k) (hk : Stk M c.st.data (48 + rt.budget))
    (hi : Img H.ro d1)
    (hD : KeyWord H.atom) {K' : BitVec 64 → X → DataMem → Prop} (hKS : KeyStep H J K K')
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hpc : c.st.pc = Host.addrOf (k + 0))
    (cont : ∀ v c', v ≠ 0#64 → Ok rt Pk H I M0 σ1 d1 M (K' v) c' → Done M rt.budget c.st.data v c'.st →
      Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c := by
  have hf := fr_toNat hk
  have hle := hk.le
  have htop := hk.top
  have h48 : fr c.st.data + BitVec.ofNat 64 48 = rspOf c.st.data := BitVec.sub_add_cancel _ _
  refine body_walk hs hKS.before hp hk hi h (j := 9) (o := 0) w0 (by decide +kernel) ⟨h48.symm, trivial⟩ hpc
    (fun h0 ↦ absurd rfl h0) fun lf hlf s hh hso c1 h1 ha1 _ _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hrg : ∀ r, reg c1.st.data r = reg s.data r := fun r ↦ by
    show c1.st.data.regs.get64 r = _
    rw [ha1.regs]
  have hall : (w0.S0.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 48)) = true := by decide +kernel
  have hoff : ∀ q, Written (envAt c.st.data c.st.data (Host.addrOf (k + 9)).toBitVec) w0.S0 q →
      (fr c.st.data).toNat ≤ q.toNat ∧ q.toNat < (fr c.st.data).toNat + 48 := fun q ⟨w, hw, b, sz, hb, h2, h3⟩ ↦ by
    have h4 := List.all_eq_true.mp hall w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
    rw [h4.1] at hb
    cases hb
    omega
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 56 →
      (∀ i < 8, findWrite 0 (o + i) w0.S0.mem = some (.reg r, i)) →
      WordAt c1.st.data.dmem (fr c.st.data + BitVec.ofNat 64 o) 8 (reg c.st.data r).toNat := fun o r ho hw ↦
    ha1.word (word_written hh.1 (r := 0) (b := fr c.st.data) (sz := 56) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))) fun i hi' ↦ by
        rw [addr_add]
        exact fr_own hk (by omega)
  have hM1 : Mid M rt.budget c.st.data 0 c1.st.data := by
    refine ⟨(hrg .rsp).trans (hh.1.regs .rsp (.ptr 0 0) rfl), (hrg .rbp).trans (hh.1.regs .rbp (.ptr 0 40) rfl),
      fun r hr ↦ (hrg r).trans ?_, pushed 32 .rbx (by decide) (by decide +kernel),
      pushed 40 .rbp (by decide) (by decide +kernel), ?_, fun q hq hq' ↦ (ha1.mem q hq).trans (hso q fun hw ↦ hq' ?_)⟩
    · have hS : w0.S0.reg r = some (.reg r) := by rcases hr with rfl | rfl | rfl | rfl <;> rfl
      exact hh.1.regs r _ hS
    · have hmap : ∀ i < 8, M (rspOf c.st.data + BitVec.ofNat 64 i) := fun i hi' ↦ by
        rw [← h48, addr_add]
        exact fr_own hk (by omega)
      rw [h48]
      refine ha1.word ((wordAt_ret fun i hi' ↦ (h.mem _ (.inl (hmap i hi'))).1).of_agree fun i hi' ↦ hso _ fun hw ↦ ?_)
        hmap
      have := hoff _ hw
      rw [toNat_add_of_lt (by omega)] at this
      omega
    · have := hoff q hw
      rw [scratch_iff hle]
      omega
  have hpc1 := call_pc hk h1 ha1 hM1 hh.2.2
  refine create_step hs hKS.before hk h1 hM1 hpc1.1 (o := 24) (by decide) (by decide)
    ((hrg .rdi).trans (hh.1.regs .rdi (.ptr 0 24) rfl)) fun c2 n h2 _ hn _ hw hpc2 hM2 hax2 _ ↦ ?_
  have hlt : n < 256 ^ 4 := hw.2 ▸ wordOf_lt_pow _ _ 4
  have hval : (Sym.load 0 24 4).eval (envAt c.st.data c2.st.data (Host.addrOf (k + 18)).toBitVec) =
      BitVec.ofNat 64 n := load_eval rfl hw
  refine body_walk hs hKS.before hp hk hi h2 (j := 18) (o := 8) w9 (by decide +kernel) ⟨hM2.rsp, hM2.rbp, trivial⟩
    (hpc2.trans hpc1.2) (fun _ ↦ hM2) fun lf hlf s hh hso c3 h3 ha3 hky3 hmid ↦ ?_
  have hrg : ∀ r, reg c3.st.data r = reg s.data r := fun r ↦ by
    show c3.st.data.regs.get64 r = _
    rw [ha3.regs]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact (dead32 hh.2.1.1 hax2).elim
  rcases List.mem_cons.mp hlf with rfl | hlf
  · exact from30 hs hp hk hi hD hKS h3 (hmid 8 (by decide +kernel) (by decide)) (ha3.pc.trans hh.2.2)
      ((hrg .rax).trans (hh.1.regs .rax (.lit 0) rfl)) ((hrg .rdi).trans (hh.1.regs .rdi (.load 0 24 4) rfl))
      (ne_of_low fun h0 ↦ dead32 hh.2.1.1 h0)
      (by rw [hval, low_key hlt, hky3]; exact hn) cont
  rw [List.mem_singleton] at hlf
  subst hlf
  have h00 : c3.keys 0 := by
    have hz : ((Sym.load 0 24 4).eval
        (envAt c.st.data c2.st.data (Host.addrOf (k + 18)).toBitVec)).setWidth 32 = 0#32 :=
      is32 hh.2.1.1
    rw [hval] at hz
    obtain rfl : n = 0 := (low_key hlt).symm.trans (congrArg BitVec.toNat hz)
    exact hky3 ▸ hn
  have hM3 := hmid 0 (by decide +kernel) (by decide)
  have hpc3 := call_pc hk h3 ha3 hM3 hh.2.2
  exact create_step hs hKS.before hk h3 hM3 hpc3.1 (o := 20) (by decide) (by decide)
    ((hrg .rdi).trans (hh.1.regs .rdi (.ptr 0 20) rfl)) fun c4 n' h4 hmono hn' hnew hw' hpc4 hM4 hax4 _ ↦
    from18 hs hp hk hi hD hKS h4 hM4 (hpc4.trans hpc3.2) hax4 (hmono 0 h00) hn' (fun h0 ↦ hnew (h0 ▸ h00)) hw' cont

end

end

end ProverAsm.Runtime.Worker.LazyKey
