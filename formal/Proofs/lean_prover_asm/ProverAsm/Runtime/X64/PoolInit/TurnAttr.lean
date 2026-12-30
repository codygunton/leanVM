module

public import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks
public import ProverAsm.Runtime.X64.PoolInit.TurnFirst
public import ProverAsm.Runtime.X64.PoolInit.CallGave
public import ProverX64V3Clmul.Runtime.CallGate

/-!
# The new thread's attributes (x86-64)

`to_create`: from `pthread_attr_init`'s call (`Prepared`) to `pthread_create`'s (`AtCreate`), or a stop. **The nominal stack size the
setup asks for** is at least the size `v` kept in the frame: it is the greater of `v` and the least size `g` of the C library
(`16384` if it gives none), or, where the library refuses that with `EINVAL`, this size rounded up with `sysconf`'s answer, a
power of two (`round_le`).

`Given`: what the turn prepared for the thread; `AttrAt`: the turn between two calls of this stretch. `RefusedTwice`:
the C library refused the rounded size too, and the code prints an error and aborts (a premise about pinned code).
`RefusedTwiceBy`: the same, asked only where a possible run to the state made the second call of `pthread_attr_setstacksize` and it returned an error. In the same way `RefusalSiteBy` (`CallGave.lean`) is `RefusalSite` with the call behind the assertion.

Each call that may fail is a gate (`CallGate`), so a stretch is used with what follows it: `to_create` takes the end from `pthread_create`'s call on (`hX`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
open ProverX64V3Clmul.DispKit (CallGate)

@[expose] public section

/-- **What the turn prepared for the thread**: the start block `s`, the closure `f`, the packet `pk`, the `Thread` `t` with its name of
`l` bytes at `nm`; the counts of the `Thread` and the packet `2`. -/
structure Given [Kraken.Labels] (d : DataMem) (p t s f pk nm : BitVec 64) (i l : Nat) : Prop where
  start : StartAt d s t f
  clos : ClosureAt d f p pk i
  pack : PacketAt d pk
  align : t.toNat % 8 = 0
  strong : WordAt d t 8 2
  weak : WordAt d (t + 8#64) 8 1
  name : WordAt d (t + 24#64) 8 nm.toNat
  len : WordAt d (t + 32#64) 8 l
  name0 : nm ≠ 0
  len1 : 1 ≤ l
  parker : WordAt d (t + 40#64) 4 0

/-- The blocks the turn holds. -/
abbrev heldBlks (t s f pk nm : BitVec 64) (l : Nat) : List Topo.Blk := turnBlks s f pk t [(nm, l)]

/-- **The turn between two calls of this stretch**, `x` in R13. -/
structure AttrAt [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat) (m : MachineData)
    (p wp : BitVec 64) (i : Nat) (tbs : Nat → BitVec 64) (t s f pk nm e : BitVec 64) (l v : Nat) (x : BitVec 64)
    (σ1 : RtState) (R : List Topo.Blk) (d : MachineData) : Prop where
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (heldBlks t s f pk nm l) R d
  words : FrameWords m d [(24, t.toNat), (168, v)]
  given : Given d.dmem p t s f pk nm i l
  r12 : reg d .r12 = s
  r13 : reg d .r13 = x
  r14 : reg d .r14 = e
  rbx : reg d .rbx = pk

/-- **At `pthread_create`'s call.** -/
structure AtCreate [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (i : Nat) (tbs : Nat → BitVec 64) (A : Attrs) (t s f pk nm e : BitVec 64)
    (l v n : Nat) (σ1 : RtState) (R : List Topo.Blk) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "pthread_create"
  ret : retOf st.data = Host.addrOf (k + 491)
  rsp : rspOf st.data = fb m
  rdi : reg st.data .rdi = fb m + BitVec.ofNat 64 32
  rsi : reg st.data .rsi = fb m + BitVec.ofNat 64 248
  rdx : reg st.data .rdx = addrOf threadStartLabel
  rcx : reg st.data .rcx = s
  r15 : reg st.data .r15 = fb m + BitVec.ofNat 64 248
  at_ : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ1 R st.data
  vals : StdVals 2 tb st.data.dmem
  asked : v ≤ n
  size : A.Size st.data.dmem (fb m + BitVec.ofNat 64 248) n

section Hyps

variable [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat) (m : MachineData)
  (p wp : BitVec 64) (A : Attrs) (E : MachineState → Prop)

/-- **The library refused at directive `j`**, where the code asserts that a call's result is `0`: the run reaches `E`. -/
def RefusalSite (j : Nat) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + j) → (8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8) →
    Eventually (step1 Host.exe) E st

/-- **The library refused the rounded stack size too** (open; a refusal's named end): from directive `700` the code destroys the attributes, drops the
closure, prints the error and aborts. -/
def RefusedTwice : Prop :=
  ∀ i tbs t s f pk nm e l v x σ1 R st, st.pc = Host.addrOf (k + 700) → rspOf st.data = fb m + 8#64 →
    AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data → StdVals 2 tb st.data.dmem →
    A.Init st.data.dmem (fb m + BitVec.ofNat 64 248) → Eventually (step1 Host.exe) E st

/-- **`RefusedTwice` where the call that refused is known**: a possible run to the state makes the second call of `pthread_attr_setstacksize`, which returns to `482`, and it returns an error. -/
def RefusedTwiceBy : Prop :=
  ∀ i tbs t s f pk nm e l v x σ1 R st, st.pc = Host.addrOf (k + 700) → rspOf st.data = fb m + 8#64 →
    AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data → StdVals 2 tb st.data.dmem →
    A.Init st.data.dmem (fb m + BitVec.ofNat 64 248) → CallRefused E "pthread_attr_setstacksize" (Host.addrOf (k + 482)) st →
    Eventually (step1 Host.exe) E st

/-- An error number in EAX. -/
def RaxErr (m : MachineData) : Prop := (reg m .rax).setWidth 32 ≠ 0#32

/-- **At directive `j`**, with a word below RSP for the call that follows. -/
def SiteAt (j : Nat) (st : MachineState) : Prop := st.pc = Host.addrOf (k + j) ∧ 8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8

/-- **At `700`**, where the rounded stack size was refused too, with the turn as it was. -/
def TwiceAt (st : MachineState) : Prop :=
  ∃ i tbs t s f pk nm e l v x σ1 R, st.pc = Host.addrOf (k + 700) ∧ rspOf st.data = fb m + 8#64 ∧
    AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data ∧ StdVals 2 tb st.data.dmem ∧
    A.Init st.data.dmem (fb m + BitVec.ofNat 64 248)

/-- **What this stretch takes**: the C library's calls (external), the image's facts, and the gate of each call that may fail. -/
structure AttrHyps : Prop where
  placed : NativeRustcX64.Placed code k
  libc : SpawnLibc rt A Sc
  slots : ∀ l ∈ ["pthread_attr_setstacksize", "dlsym", "sysconf", "pthread_create"], SlotRead Sc σ c P tb m l
  dlName : ReadOnly Sc σ c P tb m (addrOf minStackNameLabel, 23)
  dlBytes : BytesAt m.dmem (addrOf minStackNameLabel) minStackName
  init : CallGate E "pthread_attr_init" (Host.addrOf (k + 443)) RaxErr (SiteAt k 646)
  size : CallGate E "pthread_attr_setstacksize" (Host.addrOf (k + 469)) (fun m ↦ RaxErr m ∧ (reg m .rax).setWidth 32 ≠ 22#32) (SiteAt k 657)
  again : CallGate E "pthread_attr_setstacksize" (Host.addrOf (k + 482)) RaxErr (TwiceAt k rt Sc σ c P tb off T m p wp A)
  destroy : CallGate E "pthread_attr_destroy" (Host.addrOf (k + 496)) RaxErr (SiteAt k 694)

end Hyps

end

public section

/-! ## Arithmetic of the tests -/

theorem size_max (env : Env) [Kraken.Labels] : (maxS.eval env).toNat = max (env.vars 0).toNat (env.vars 1).toNat := by
  show (if (!CmpOp.apply .ult .W64 (env.vars 0) (env.vars 1) && !CmpOp.apply .eq .W64 (env.vars 0) (env.vars 1)) = true
    then env.vars 0 else env.vars 1).toNat = _
  rw [ult_apply, eq_apply]
  generalize env.vars 0 = x
  generalize env.vars 1 = y
  by_cases h : x.toNat < y.toNat
  · simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    omega
  · by_cases he : x = y
    · subst he
      simp
    · simp only [h, decide_false, Bool.not_false, beq_eq_false_iff_ne.2 he, Bool.and_self, ↓reduceIte]
      omega

theorem test32 (x : BitVec 64) : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) =
    decide (x.setWidth 32 = 0#32) := by
  have e : low .W32 (BinOp.apply .and .W32 x x) = x.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, low, ext]
  show (low .W32 (BinOp.apply .and .W32 x x) == (0#32 : BitVec 32)) = _
  rw [e]
  rfl

/-- The comparison with `EINVAL`. -/
theorem test22 (x : BitVec 64) : CmpOp.apply .eq .W32 x (BitVec.ofNat 64 22) = decide (x.setWidth 32 = 22#32) := rfl

theorem test64 (x : BitVec 64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) =
    decide (x = 0) := by
  have e : BinOp.apply .and .W64 x x = x := by
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, low, ext]
  rw [e, eq_apply]
  rfl

/-- **A size rounded up with a power of two** is not smaller. -/
theorem round_le {ps x : BitVec 64} {j : Nat} (hj : j < 63) (hp : ps.toNat = 2 ^ j) (hx : x.toNat < 2 ^ 63) :
    x.toNat ≤ ((ps + x - 1#64) &&& -ps).toNat := by
  have h1 : 2 ^ j ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
  have h0 : 0 < 2 ^ j := Nat.two_pow_pos j
  have hy : (ps + x - 1#64).toNat = 2 ^ j + x.toNat - 1 := by bv_omega
  have hm : (ps - 1#64).toNat = 2 ^ j - 1 := by bv_omega
  have hn : -ps = ~~~(ps - 1#64) := by bv_omega
  generalize ps + x - 1#64 = y at hy ⊢
  have hsplit : (y &&& (ps - 1#64)) + (y &&& ~~~(ps - 1#64)) = y := by
    have hz : (y &&& (ps - 1#64)) &&& (y &&& ~~~(ps - 1#64)) = 0#64 := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases y[i] <;> cases (ps - 1#64)[i] <;> rfl
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hz]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or]
    cases y[i] <;> cases (ps - 1#64)[i] <;> rfl
  have hle : (y &&& (ps - 1#64)).toNat ≤ 2 ^ j - 1 := by
    rw [BitVec.toNat_and, hm]
    exact Nat.and_le_right
  have hs := congrArg BitVec.toNat hsplit
  rw [BitVec.toNat_add] at hs
  have hmod := Nat.mod_le ((y &&& (ps - 1#64)).toNat + (y &&& ~~~(ps - 1#64)).toNat) (2 ^ 64)
  rw [hn]
  omega

section Turn

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp t s f pk nm e x x' : BitVec 64}
  {off T i l v : Nat} {tbs : Nat → BitVec 64} {m d d' : MachineData} {R Us : List Topo.Blk} {G : BitVec 64 → Prop}
  {A : Attrs} {E : MachineState → Prop} {Rs : List (BitVec 64 × Nat)}

omit [Host] in
theorem Given.keep [Kraken.Labels] {d d' : DataMem} (h : Given d p t s f pk nm i l)
    (he : ∀ q, InBlks (heldBlks t s f pk nm l) q → d'.get? q = d.get? q) : Given d' p t s f pk nm i l := by
  have hs : ∀ q, InRange s 24 q → d'.get? q = d.get? q := fun q hq ↦ he q ⟨(s, 24), by simp [turnBlks], hq⟩
  have hf : ∀ q, InRange f 64 q → d'.get? q = d.get? q := fun q hq ↦ he q ⟨(f, 64), by simp [turnBlks], hq⟩
  have hp : ∀ q, InRange pk 48 q → d'.get? q = d.get? q := fun q hq ↦ he q ⟨(pk, 48), by simp [turnBlks], hq⟩
  have ht : ∀ q, InRange t 48 q → d'.get? q = d.get? q := fun q hq ↦ he q ⟨(t, 48), by simp [turnBlks], hq⟩
  obtain ⟨⟨s1, s2, s3⟩, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨⟨word_blk0 (n := 24) (by decide) (by decide) hs s1, word_blk (o := 8) (n := 24) (by decide) (by decide) hs s2,
      word_blk (o := 16) (n := 24) (by decide) (by decide) hs s3⟩, h2.keep hf,
    h3.keep hp, h4, word_blk0 (n := 48) (by decide) (by decide) ht h5,
    word_blk (o := 8) (n := 48) (by decide) (by decide) ht h6, word_blk (o := 24) (n := 48) (by decide) (by decide) ht h7,
    word_blk (o := 32) (n := 48) (by decide) (by decide) ht h8, h9, h10,
    word_blk (o := 40) (n := 48) (by decide) (by decide) ht h11⟩

/-- A call of the C library that std does not repeat, as an effect. -/
theorem lib_effect {σ' : RtState} (h : LibRet rt Sc σ σ' G d d') : Eff rt Sc σ σ' G [] [] d d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨rtPost_mono h1 (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp ↦ (h2 p hp).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun _ hb ↦ (nomatch hb), h4, h5,
    fun b hb ↦ .inl (by rw [h3] at hb; exact hb)⟩

omit [Host] in
/-- The frame's words are at multiples of `8`. -/
theorem fb_al [Kraken.Labels] (h : ClosurePre rt Sc σ c P T m) {o : Nat} (ho : o % 8 = 0) (hn : o < 744) :
    (fb m + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have h3 := h.al
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by rw [fb_toNat h.rtp]; omega), fb_toNat h.rtp]
  omega

/-- The attributes' bytes are the frame's. -/
theorem attr_turnW (h : ClosurePre rt Sc σ c P T m) {q : BitVec 64}
    (hq : InRange (fb m + BitVec.ofNat 64 248) attrBytes q) : TurnW Sc tb m q :=
  frame_turnW h (o := 248) (n := 56) (by decide) (by decide) (by decide) hq

/-- **A call of this stretch** that writes at most the attributes. -/
theorem AttrAt.call (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R d) (hv : StdVals 2 tb d.dmem) (hr : rspOf d = fb m)
    (ho : ∃ σ2, LibRet rt Sc σ1 σ2 G d d') (hG : ∀ q, G q → InRange (fb m + BitVec.ofNat 64 248) attrBytes q) :
    ∃ σ2 R', AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ2 R' d' ∧ StdVals 2 tb d'.dmem ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) ∧
      ∀ q, InRange (fb m) 744 q → ¬ G q → d'.dmem.get? q = d.dmem.get? q := by
  obtain ⟨σ2, ho⟩ := ho
  have he := lib_effect ho
  obtain ⟨⟨R', hi'⟩, hb, hf, hst⟩ := turn_call0 h hs a.turn hr he fun q hq ↦ attr_turnW h (hG q hq)
  have hsv : ∀ r, calleeSaved r = true → reg d' r = reg d r := he.post.1.1
  refine ⟨σ2, R', ⟨hi', fun y hy ↦ (a.words y hy).of_agree fun j hj ↦ ?_, a.given.keep hb, (hsv .r12 rfl).trans a.r12,
    (hsv .r13 rfl).trans a.r13, (hsv .r14 rfl).trans a.r14, (hsv .rbx rfl).trans a.rbx⟩,
    hv.keep fun q hq ↦ hst q hq.std fun hc ↦ frame_std h hs (o := 248) (n := 56) (by decide) (by decide) (hG q hc) hq.std,
    hsv, hf⟩
  have hy' : y.1 + 8 ≤ 248 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have hq : InRange (fb m + BitVec.ofNat 64 y.1) 8 (fb m + BitVec.ofNat 64 y.1 + BitVec.ofNat 64 j) :=
    inRange_ofNat hj (by omega)
  refine hf _ (by rw [addr_add]; exact inRange_ofNat (by omega) (by omega)) fun hc ↦ ?_
  have e1 := (fb_in h.rtp (o := 248) (n := 56) (by decide) (by decide)).1 (hG _ hc)
  have e2 := (fb_in h.rtp (by omega) (by omega)).1 hq
  omega

/-- The attributes' bytes after a walk that writes none of them. -/
theorem attr_bytes {env : Env} {S : SState} (hm : Match env S d') (hb : env.regions[0]? = some (fb m, 744))
    (hf : ∀ o ∈ attrOs, ∀ j < 8, findWrite 0 (o + j) S.mem = none) (j : Nat) (hj : j < attrBytes) :
    d'.dmem.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 j) =
      env.mem0.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 j) := by
  have hj' : j < 56 := hj
  have ho : ∀ y < 7, 248 + 8 * y ∈ attrOs := by decide
  have := hf (248 + 8 * (j / 8)) (ho _ (by omega)) (j % 8) (by omega)
  rw [addr_add, hm.mem 0 (fb m) 744 hb (248 + j) (by omega)]
  unfold memByte
  rw [show 248 + 8 * (j / 8) + j % 8 = 248 + j by omega] at this
  rw [this]

/-- **A walk of this stretch.** -/
theorem attr_walk (hp : NativeRustcX64.Placed code k) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    {st : MachineState} {j : Nat} (hpc : st.pc = Host.addrOf (k + j))
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R st.data)
    {cuts : List Nat} {S : SState} {lv : List Leaf} (hw : run code jumpTargets cuts j S = some lv) {env : Env}
    (he : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = st.data.dmem) (hg : ∀ r, env.regs r = reg st.data r)
    (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, b ∈ spawnStatics tb ∧ 0 < b.2) (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r) (hm : Match env S st.data) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    {sz : List Nat} (hsz : Us.map (·.2) = sz) (hok : statesOk sz attrOs (lv.map (·.S)) = true)
    (hk : ∀ S ∈ lv.map (·.S), ∀ r ∈ attrRegs, S.reg r = some (.reg r)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧
      (reg st'.data .r13 = x' → AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x' σ1 R st'.data) ∧
      (∀ j < attrBytes, st'.data.dmem.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 j)) ∧
      SameOutside st.data.dmem st'.data.dmem (WalkW Sc m Us)) st := by
  refine (turn_walk0 hp h hs hpc a.turn hw he hd hro (fun b hb ↦ ⟨.inr (hU b hb).1, (hU b hb).2⟩) hUU hR hm hret hsz hok
    (L := [(24, t.toNat), (168, v)]) (by simp [attrOs]) a.words).mono fun st' ⟨lf, hlf, hh, hi', hw', hso⟩ ↦ ?_
  have hS := List.mem_map_of_mem (f := (·.S)) hlf
  have hr : ∀ r ∈ attrRegs, reg st'.data r = reg st.data r := fun r hr ↦
    (hh.1.regs _ _ (hk _ hS r hr)).trans (hg r)
  refine ⟨lf, hlf, hh, fun hx ↦ ⟨hi', hw', a.given.keep fun q hq ↦ a.turn.blk_same h hs hso hq fun ⟨b, hb, hq'⟩ ↦
      (new_off h hs (a.turn.blk q hq).1.1).2.2 ⟨b, (hU b hb).1, hq'⟩, (hr .r12 (by simp [attrRegs])).trans a.r12, hx,
    (hr .r14 (by simp [attrRegs])).trans a.r14, (hr .rbx (by simp [attrRegs])).trans a.rbx⟩, fun j hj ↦ ?_, hso⟩
  rw [attr_bytes hh.1 (by rw [he]; rfl) (statesOk_spec hok hS).2 j hj, hd]

omit [Host] in
/-- **The kept statics after a stretch that may have written `DLSYM`.** -/
theorem vals_dlsym [Kraken.Labels] (hs : SpawnReady Sc σ c P tb m)
    (hw : SameOutside d.dmem d'.dmem (WalkW Sc m [(addrOf minStackDlsymLabel, 8)])) (hv : StdVals 2 tb d.dmem)
    (hf : ∃ f, WordAt d'.dmem (addrOf minStackDlsymLabel) 8 f.toNat ∧ (f = 0 ∨ f = 1 ∨ f = addrOf minStackFnLabel)) :
    StdVals 2 tb d'.dmem := by
  have hn : ∀ r ∈ spawnStatics tb, NoWrap r.1 r.2 := fun r hr ↦ (hs.std r hr).2.1
  obtain ⟨⟨hmn, -⟩, ⟨hlk, hhk, -⟩, -⟩ := std_apart hs.apart
  have hdn := hn (addrOf minStackDlsymLabel, 8) (by simp [spawnStatics])
  have keep : ∀ r ∈ spawnStatics tb, Apart (addrOf minStackDlsymLabel) 8 r.1 r.2 → ∀ q, InRange r.1 r.2 q →
      d'.dmem.get? q = d.dmem.get? q := fun r hr ha q hq ↦ hw q fun hc ↦ hc.elim
    (fun hc ↦ (hs.stdOff q ⟨r, hr, hq⟩).1 (.inl hc.1)) fun hc ↦ off_of_apart ha hdn (hn r hr) hq (inBlks_single.mp hc)
  obtain ⟨h1, ⟨h2, b, hb, h3⟩, -, h6, h7, h8⟩ := hv
  have hkm := keep (addrOf spawnMinLabel, 8) (by simp [spawnStatics]) (Or.symm hmn)
  have hks := keep (spawnHooksCell tb, 16) (by simp [spawnStatics]) hhk
  exact ⟨word_blk0 (n := 12) (by decide) (by decide) (keep (addrOf envLockLabel, 12) (by simp [spawnStatics]) hlk) h1,
    ⟨word_blk0 (n := 16) (by decide) (by decide) hks h2, b, hb,
      word_blk (o := 8) (n := 16) (by decide) (by decide) hks h3⟩, hf,
    h6.imp (word_blk0 (n := 8) (by decide) (by decide) hkm) (word_blk0 (n := 8) (by decide) (by decide) hkm),
    fun h ↦ word_blk0 (n := 8) (by decide) (by decide) hkm (h7 h),
    fun h ↦ word_blk (o := 8) (n := 16) (by decide) (by decide) hks (h8 h)⟩

/-- A walk through `l`'s GOT slot: its environment describes the state. -/
theorem slot_match {st : MachineState} {l' : Label} {vars : Nat → BitVec 64} {ret : BitVec 64} {ks : List (Reg64 × Sym)}
    (hsl : SlotRead Sc σ c P tb m l') (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Us R st.data)
    (hr : rspOf st.data = fb m + 8#64)
    (hk : AllOf (fun y : Reg64 × Sym ↦ st.data.regs.get64 y.1 =
      y.2.eval { Env.ofMachine st.data [(fb m, 744), (gotAddr l', 8)] vars ret with roRegions := [1] }) ks) :
    Match { Env.ofMachine st.data [(fb m, 744), (gotAddr l', 8)] vars ret with roRegions := [1] } (slotS l' ks) st.data := by
  have hb : Match { Env.ofMachine st.data [(fb m, 744), (gotAddr l', 8)] vars ret with roRegions := [1] }
      (initRo [1] [744, 8] ((.rsp, .ptr 0 8) :: ks) [(gotLabel l', 1)]) st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, hk⟩ ⟨rfl, trivial⟩ trivial trivial
  exact hb.withKnownBytes (known_word (x := (Kraken.label! l').toBitVec.toNat) (wz (hi.ro_word hsl.1 hsl.2)) (by decide)
    (ofNat_toNat64 _).symm)

/-- **From `461` to `pthread_create`'s call**: the least size `g` in RCX. -/
theorem ask_size (H : AttrHyps k rt Sc σ c P tb off T m p wp A E) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 461))
    (hr : rspOf st.data = fb m + 8#64) (hv : StdVals 2 tb st.data.dmem) (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248))
    (hv63 : v < 2 ^ 63) (hg : (reg st.data .rcx).toNat < 2 ^ 63)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ1 R st.data)
    (hX : ∀ st', (∃ n σ2 R', AtCreate k rt Sc σ c P tb off T m p wp i tbs A t s f pk nm e l v n σ2 R' st') → Eventually (step1 Host.exe) E st') :
    Eventually (step1 Host.exe) E st := by
  have ro1 : ∀ {l' : Label}, SlotRead Sc σ c P tb m l' → ∀ r ∈ [(gotAddr l', 8)], ReadOnly Sc σ c P tb m r :=
    fun hsl r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact hsl.1
  have r1 : ∀ r, r ∉ [1] → r < 0 + 1 + 1 → r < 0 + 1 := fun r h1 h2 ↦ ro_one (n := 1) h1 h2
  -- from `484`, the size set, to the creation's call
  have create : ∀ {st4 : MachineState} {n : Nat} {σ4 : RtState} {R4 : List Topo.Blk}, st4.pc = Host.addrOf (k + 484) →
      rspOf st4.data = fb m + 8#64 → reg st4.data .r15 = fb m + BitVec.ofNat 64 248 → StdVals 2 tb st4.data.dmem →
      v ≤ n → A.Size st4.data.dmem (fb m + BitVec.ofNat 64 248) n →
      AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ4 R4 st4.data →
      Eventually (step1 Host.exe) E st4 :=
    fun {st4 n σ4 R4} hpc4 hr4 h15 hv4 hn hsz4 a4 ↦ by
      have hsl := H.slots "pthread_create" (by simp)
      refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs hpc4 a4 tA10 (Us := [])
        (Rs := [(gotAddr "pthread_create", 8)])
        (env := { Env.ofMachine st4.data [(fb m, 744), (gotAddr "pthread_create", 8)] (fun _ ↦ 0)
          (Host.addrOf (k + 491)).toBitVec with roRegions := [1] }) rfl rfl (fun _ ↦ rfl) r1 nofun .nil (ro1 hsl)
        (slot_match hsl a4.turn hr4 ⟨h15, trivial⟩) (by
          intro lf hlf
          simp only [List.mem_singleton] at hlf
          subst hlf; rfl) rfl tA10_ok (fun S hS r hr ↦ tA10_keep S hS r (List.mem_cons_of_mem _ hr)))
        fun st5 ⟨lf, hlf, hh, ha, hb, hso⟩ ↦ hX _ ⟨n, σ4, R4, ?_⟩
      simp only [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := tA10_regs
      exact ⟨hh.2.2.1, hh.2.2.2, (hh.1.regs _ _ g1).trans (ptr0_eval _ 0), hh.1.regs _ _ g2, hh.1.regs _ _ g3,
        hh.1.regs _ _ g4, (hh.1.regs _ _ g5).trans a4.r12, hh.1.regs _ _ g6,
        ha ((hh.1.regs _ _ (tA10_keep _ (by simp) .r13 (by simp))).trans a4.r13),
        vals_same hs hso (fun _ _ ↦ not_inBlks_nil) hv4, hn, A.size_frame _ _ _ _ hsz4 hb⟩
  -- the call of `pthread_attr_setstacksize`
  have setsz : ∀ {st4 : MachineState} {j : Nat} {n : BitVec 64} {σ4 : RtState} {R4 : List Topo.Blk},
      st4.pc = Kraken.label! "pthread_attr_setstacksize" → retOf st4.data = Host.addrOf (k + j) → rspOf st4.data = fb m →
      reg st4.data .rdi = fb m + BitVec.ofNat 64 248 → reg st4.data .rsi = n → StdVals 2 tb st4.data.dmem →
      A.Init st4.data.dmem (fb m + BitVec.ofNat 64 248) →
      AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ4 R4 st4.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧ rspOf st'.data = fb m + 8#64 ∧
        (∀ r, calleeSaved r = true → reg st'.data r = reg st4.data r) ∧ StdVals 2 tb st'.data.dmem ∧
        (((reg st'.data .rax).setWidth 32 = 0#32 ∧ A.Size st'.data.dmem (fb m + BitVec.ofNat 64 248) n.toNat) ∨
          ((reg st'.data .rax).setWidth 32 ≠ 0#32 ∧ A.Init st'.data.dmem (fb m + BitVec.ofNat 64 248))) ∧
        ∃ σ5 R5, AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ5 R5 st'.data) st4 :=
    fun {st4 j n σ4 R4} hpc4 hret hr4 hdi hsi hv4 hI4 a4 ↦ by
      have hfo := a4.turn.frame_out h hr4 (o := 248) (n := 56) (by decide) (by decide) (by decide)
      refine (Spec.apply (H.libc.attrStack σ4) hpc4 ⟨⟨(a4.turn.entry (take := []) h hs hr4).1, by rw [hdi]; exact hfo.1,
        by rw [hdi]; exact hfo.2, by rw [hdi]; exact fb_al h (by decide) (by decide)⟩, by rw [hdi]; exact hI4⟩).mono fun st5 ⟨hpc5, hr5, ho, hres⟩ ↦ ?_
      rw [hdi] at ho hres
      rw [hsi] at hres
      obtain ⟨σ5, R5, a5, hv5, hsv, -⟩ := a4.call h hs hv4 hr4 ho fun _ hq ↦ hq
      exact ⟨hpc5.trans hret, by rw [hr5, hr4], hsv, hv5, hres, σ5, R5, a5⟩
  -- the first call
  have hsl := H.slots "pthread_attr_setstacksize" (by simp)
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (gotAddr "pthread_attr_setstacksize", 8)]
    (fun j ↦ if j = 0 then reg st.data .rcx else BitVec.ofNat 64 v) (Host.addrOf (k + 469)).toBitVec with roRegions := [1] }
  have hb0 : Match env (slotS "pthread_attr_setstacksize" [(.rcx, .var 0)]) st.data :=
    slot_match hsl a.turn hr ⟨rfl, trivial⟩
  have hm0 : Match env a6S st.data := hb0.withKnownBytes
    (known_word (x := v) (a.words (168, v) (by simp)) (by decide) rfl)
  refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs hpc a tA6 (env := env) (Us := [])
    (Rs := [(gotAddr "pthread_attr_setstacksize", 8)]) rfl rfl (fun _ ↦ rfl) r1 nofun .nil (ro1 hsl) hm0 (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; rfl) rfl tA6_ok fun S hS r hr ↦ tA6_keep S hS r (List.mem_cons_of_mem _ hr))
    fun st1 ⟨lf, hlf, hh, ha, hb, hso⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨g1, g2, g3, g4, g5⟩ := tA6_regs
  have hsize : (maxS.eval env).toNat = max (reg st.data .rcx).toNat v :=
    (size_max env).trans (congrArg (max _) (toNat_ofNat_lt (by omega)))
  refine H.size hh.2.2.1 hh.2.2.2 (setsz hh.2.2.1 hh.2.2.2 ((hh.1.regs _ _ g1).trans (ptr0_eval env 0)) (hh.1.regs _ _ g2)
    (hh.1.regs _ _ g3) (vals_same hs hso (fun _ _ ↦ not_inBlks_nil) hv) (A.init_frame _ _ _ hI hb)
    (ha ((hh.1.regs _ _ (tA6_keep _ (by simp) .r13 (by simp))).trans a.r13)))
    fun st2 ⟨hpc2, hr2, hsv2, hv2, hres2, σ2, R2, a2⟩ ↦ .inr ⟨hpc2, hr2.trans (congrArg (· + 8#64) ((hh.1.regs _ _ g1).trans (ptr0_eval env 0)).symm), ?_⟩
  have h152 : reg st2.data .r15 = fb m + BitVec.ofNat 64 248 := (hsv2 .r15 rfl).trans (hh.1.regs _ _ g5)
  have hbp2 : reg st2.data .rbp = maxS.eval env := (hsv2 .rbp rfl).trans (hh.1.regs _ _ g4)
  -- its result
  have hsl' := H.slots "sysconf" (by simp)
  refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs hpc2 a2 tA7
    (env := { Env.ofMachine st2.data [(fb m, 744), (gotAddr "sysconf", 8)] (fun _ ↦ reg st2.data .rax)
      (Host.addrOf (k + 476)).toBitVec with roRegions := [1] }) (Us := []) (Rs := [(gotAddr "sysconf", 8)]) rfl rfl
    (fun _ ↦ rfl) r1 nofun .nil (ro1 hsl') (slot_match hsl' a2.turn hr2 ⟨rfl, trivial⟩) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl | rfl <;> trivial) rfl tA7_ok
      fun S hS r hr ↦ tA7_keep S hS r (List.mem_cons_of_mem _ hr)) fun st3 ⟨lf, hlf, hh3, ha3, hb3, hso3⟩ ↦ ?_
  have hv3 := vals_same hs hso3 (fun _ _ ↦ not_inBlks_nil) hv2
  obtain ⟨⟨f1, f2⟩, f3, f4, f5, f6, f7⟩ := tA7_regs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- the size is set
    have hc : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) =
      true := hh3.2.1.1
    rw [test32, decide_eq_true_eq] at hc
    have hsz2 := hres2.elim (·.2) fun h' ↦ absurd hc h'.1
    refine .done _ (.inr ?_)
    exact create hh3.2.2 ((hh3.1.regs _ _ f1).trans (rsp8 rfl)) ((hh3.1.regs _ _ f2).trans h152) hv3
      (by rw [hsize]; exact Nat.le_max_right _ _) (A.size_frame _ _ _ _ hsz2 hb3)
      (ha3 ((hh3.1.regs _ _ (tA7_keep _ (by simp) .r13 (by simp))).trans a2.r13))
  · -- an error other than `EINVAL`
    have hc : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) =
      false := hh3.2.1.2.1
    have hc' : (!CmpOp.apply .eq .W32 (reg st2.data .rax) (BitVec.ofNat 64 22)) = true := hh3.2.1.1
    rw [test32, decide_eq_false_iff_not] at hc
    rw [test22, Bool.not_eq_true', decide_eq_false_iff_not] at hc'
    exact .done _ (.inl ⟨⟨hc, hc'⟩, hh3.2.2, site8 h.rtp ((hh3.1.regs _ _ f3).trans (rsp8 rfl))
      (ha3 ((hh3.1.regs _ _ (tA7_keep _ (by simp) .r13 (by simp))).trans a2.r13)).turn.fr.off⟩)
  · -- `EINVAL`: the page size
    refine .done _ (.inr ?_)
    have hc : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) =
      false := hh3.2.1.2.1
    rw [test32, decide_eq_false_iff_not] at hc
    have hI2 := hres2.elim (fun h' ↦ absurd h'.1 hc) (·.2)
    have a3 := ha3 ((hh3.1.regs _ _ (tA7_keep _ (by simp) .r13 (by simp))).trans a2.r13)
    have hr3 : rspOf st3.data = fb m := (hh3.1.regs _ _ f4).trans (ptr0_eval _ 0)
    refine Eventually.bind (Spec.apply (H.libc.sysconf σ2) hh3.2.2.1 ⟨(a3.turn.entry (take := []) h hs hr3).1, by
      rw [show reg st3.data .rdi = BitVec.ofNat 64 30 from hh3.1.regs _ _ f5]; rfl⟩) fun st4 ⟨hpc4, hr4, ho4, jp, hjp, hps⟩ ↦ ?_
    obtain ⟨σ4, R4, a4, hv4, hsv4, hf4⟩ := a3.call h hs hv3 hr3 ho4 fun _ h ↦ h.elim
    have hI4 : A.Init st4.data.dmem (fb m + BitVec.ofNat 64 248) := A.init_frame _ _ _ (A.init_frame _ _ _ hI2 hb3)
      fun j hj ↦ hf4 _ (by rw [addr_add]; exact inRange_ofNat (by have : j < 56 := hj; omega) (by have : j < 56 := hj; omega)) id
    have h154 : reg st4.data .r15 = fb m + BitVec.ofNat 64 248 :=
      (hsv4 .r15 rfl).trans ((hh3.1.regs _ _ f6).trans h152)
    have hbp4 : reg st4.data .rbp = maxS.eval env := (hsv4 .rbp rfl).trans ((hh3.1.regs _ _ f7).trans hbp2)
    let env8 : Env := { Env.ofMachine st4.data [(fb m, 744), (gotAddr "pthread_attr_setstacksize", 8)]
      (fun j ↦ if j = 0 then reg st4.data .rax else maxS.eval env) (Host.addrOf (k + 482)).toBitVec with roRegions := [1] }
    refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs (hpc4.trans hh3.2.2.2) a4 tA8
      (env := env8) (Us := []) (Rs := [(gotAddr "pthread_attr_setstacksize", 8)]) rfl rfl (fun _ ↦ rfl) r1 nofun .nil
      (ro1 hsl) (slot_match hsl a4.turn (by rw [hr4, hr3]) ⟨rfl, hbp4, h154, trivial⟩) (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; rfl) rfl tA8_ok fun S hS r hr ↦ tA8_keep S hS r (List.mem_cons_of_mem _ hr))
      fun st5 ⟨lf, hlf, hh5, ha5, hb5, hso5⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨e1, e2, e3, e4⟩ := tA8_regs
    refine H.again hh5.2.2.1 hh5.2.2.2 (setsz hh5.2.2.1 hh5.2.2.2 ((hh5.1.regs _ _ e1).trans (ptr0_eval env8 0)) (hh5.1.regs _ _ e2)
      (hh5.1.regs _ _ e3) (vals_same hs hso5 (fun _ _ ↦ not_inBlks_nil) hv4) (A.init_frame _ _ _ hI4 hb5)
      (ha5 ((hh5.1.regs _ _ (tA8_keep _ (by simp) .r13 (by simp))).trans a4.r13)))
      fun st6 ⟨hpc6, hr6, hsv6, hv6, hres6, σ6, R6, a6⟩ ↦ .inr ⟨hpc6, hr6.trans (congrArg (· + 8#64) ((hh5.1.regs _ _ e1).trans (ptr0_eval env8 0)).symm), ?_⟩
    have h156 : reg st6.data .r15 = fb m + BitVec.ofNat 64 248 := (hsv6 .r15 rfl).trans (hh5.1.regs _ _ e4)
    have hround : (roundS.eval env8).toNat =
        ((reg st4.data .rax + maxS.eval env - 1#64) &&& -reg st4.data .rax).toNat := by
      show (BinOp.apply .and .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg st4.data .rax) (maxS.eval env))
        (BitVec.ofNat 64 1)) (UnOp.apply .neg .W64 (reg st4.data .rax))).toNat = _
      simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
    refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs hpc6 a6 tA9
      (env := Env.ofMachine st6.data [(fb m, 744)] (fun _ ↦ reg st6.data .rax) 0) (Us := []) (Rs := []) rfl rfl
      (fun _ ↦ rfl) (fun r _ h ↦ h) nofun .nil nofun
      (match_ofMachine ⟨rfl, trivial⟩ ⟨hr6.trans (rsp8 rfl).symm, rfl, trivial⟩ trivial trivial trivial) (by
        intro lf hlf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl <;> trivial) rfl tA9_ok
        fun S hS r hr ↦ tA9_keep S hS r (List.mem_cons_of_mem _ hr)) fun st7 ⟨lf, hlf, hh7, ha7, hb7, hso7⟩ ↦ ?_
    have hv7 := vals_same hs hso7 (fun _ _ ↦ not_inBlks_nil) hv6
    obtain ⟨d1, d2, d3⟩ := tA9_regs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · -- refused again
      have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st6.data .rax) (reg st6.data .rax))
        (BitVec.ofNat 64 0)) = true := hh7.2.1.1
      rw [test32, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      have hI6 := hres6.elim (fun h' ↦ absurd h'.1 hc) (·.2)
      exact .done _ (.inl ⟨hc, _, _, _, _, _, _, _, _, _, _, _, _, _, hh7.2.2, (hh7.1.regs _ _ d1).trans (rsp8 rfl),
        ha7 ((hh7.1.regs _ _ (tA9_keep _ (by simp) .r13 (by simp))).trans a6.r13), hv7, A.init_frame _ _ _ hI6 hb7⟩)
    · have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st6.data .rax) (reg st6.data .rax))
        (BitVec.ofNat 64 0)) = false := hh7.2.1.1
      rw [test32, Bool.not_eq_false', decide_eq_true_eq] at hc
      have hsz6 := hres6.elim (·.2) fun h' ↦ absurd hc h'.1
      refine .done _ (.inr ?_)
      exact create hh7.2.2 ((hh7.1.regs _ _ d2).trans (rsp8 rfl)) ((hh7.1.regs _ _ d3).trans h156) hv7
        (by
          rw [hround]
          exact Nat.le_trans (by rw [hsize]; exact Nat.le_max_right _ _) (round_le hjp hps (by rw [hsize]; omega)))
        (A.size_frame _ _ _ _ hsz6 hb7)
        (ha7 ((hh7.1.regs _ _ (tA9_keep _ (by simp) .r13 (by simp))).trans a6.r13))

/-- **From `453`, `__pthread_get_minstack`'s address in RAX, to `pthread_create`'s call.** -/
theorem call_min (H : AttrHyps k rt Sc σ c P tb off T m p wp A E) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 453))
    (hr : rspOf st.data = fb m + 8#64) (hv : StdVals 2 tb st.data.dmem) (hI : A.Init st.data.dmem (fb m + BitVec.ofNat 64 248))
    (hv63 : v < 2 ^ 63) (hax : reg st.data .rax = addrOf minStackFnLabel) (h0 : reg st.data .rax ≠ 0)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ1 R st.data)
    (hX : ∀ st', (∃ n σ2 R', AtCreate k rt Sc σ c P tb off T m p wp i tbs A t s f pk nm e l v n σ2 R' st') → Eventually (step1 Host.exe) E st') :
    Eventually (step1 Host.exe) E st := by
  refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs hpc a tA4
    (env := Env.ofMachine st.data [(fb m, 744)] (fun _ ↦ reg st.data .rax) (Host.addrOf (k + 456)).toBitVec) (Us := [])
    (Rs := []) rfl rfl (fun _ ↦ rfl) (fun r _ h ↦ h) nofun .nil nofun
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (rsp8 rfl).symm, rfl, trivial⟩ trivial trivial trivial) (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; rfl) rfl tA4_ok fun S hS r hr ↦ tA4_keep S hS r (List.mem_cons_of_mem _ hr))
    fun st1 ⟨lf, hlf, hh, ha, hb, hso⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have a1 := ha ((hh.1.regs _ _ (tA4_keep _ (by simp) .r13 (by simp))).trans a.r13)
  have hr1 : rspOf st1.data = fb m := (hh.1.regs _ _ tA4_rsp).trans (ptr0_eval _ 0)
  have hpc1 : st1.pc = Kraken.label! minStackFnLabel := by
    have : st1.pc = Int64.ofBitVec (reg st.data .rax) := hh.2.2.1
    rw [this, hax]
    exact Int64.ofBitVec_toBitVec _
  refine Eventually.bind (Spec.apply (H.libc.minStack (fun hc ↦ h0 (hax.trans hc)) σ1) hpc1
    (a1.turn.entry (take := []) h hs hr1).1) fun st2 ⟨hpc2, hr2, ho, hg63⟩ ↦ ?_
  obtain ⟨σ2, R2, a2, hv2, hsv2, hf2⟩ := a1.call h hs (vals_same hs hso (fun _ _ ↦ not_inBlks_nil) hv) hr1 ho
    fun _ h ↦ h.elim
  have hI2 : A.Init st2.data.dmem (fb m + BitVec.ofNat 64 248) := A.init_frame _ _ _ (A.init_frame _ _ _ hI hb)
    fun j hj ↦ hf2 _ (by rw [addr_add]; exact inRange_ofNat (by have : j < 56 := hj; omega) (by have : j < 56 := hj; omega)) id
  refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs (hpc2.trans hh.2.2.2) a2 tA5
    (env := Env.ofMachine st2.data [(fb m, 744)] (fun _ ↦ reg st2.data .rax) 0) (Us := []) (Rs := []) rfl rfl
    (fun _ ↦ rfl) (fun r _ h ↦ h) nofun .nil nofun (match_ofMachine ⟨rfl, trivial⟩
      ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (rsp8 rfl).symm, rfl, trivial⟩ trivial trivial trivial) (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; trivial) rfl tA5_ok fun S hS r hr ↦ tA5_keep S hS r (List.mem_cons_of_mem _ hr))
    fun st3 ⟨lf, hlf, hh3, ha3, hb3, hso3⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  exact ask_size H h hs hh3.2.2 ((hh3.1.regs _ _ tA5_regs.1).trans (rsp8 rfl))
    (vals_same hs hso3 (fun _ _ ↦ not_inBlks_nil) hv2) (A.init_frame _ _ _ hI2 hb3) hv63
    (by rw [show reg st3.data .rcx = reg st2.data .rax from hh3.1.regs _ _ tA5_regs.2]; exact hg63)
    (ha3 ((hh3.1.regs _ _ (tA5_keep _ (by simp) .r13 (by simp))).trans a2.r13)) hX

/-- **From `pthread_attr_init`'s call**, with the end that `pthread_create`'s call has (`hX`). -/
theorem to_create (H : AttrHyps k rt Sc σ c P tb off T m p wp A E) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) {st : MachineState} (a : Prepared k rt Sc σ c P tb off T m p wp i tbs st)
    (hX : ∀ st', (∃ t s f pk nm e l n σ2 R', AtCreate k rt Sc σ c P tb off T m p wp i tbs A t s f pk nm e l spawnDefaultStack n σ2 R' st') → Eventually (step1 Host.exe) E st') :
    Eventually (step1 Host.exe) E st := by
  obtain ⟨σ1, R, t, nm, l, e, d0, s, f, pk, hth, hv0, b⟩ := a
  have hX' : ∀ st', (∃ n σ2 R', AtCreate k rt Sc σ c P tb off T m p wp i tbs A t s f pk nm e l spawnDefaultStack n σ2 R' st') → Eventually (step1 Host.exe) E st' :=
    fun st' ⟨n, σ2, R', h'⟩ ↦ hX st' ⟨t, s, f, pk, nm, e, l, n, σ2, R', h'⟩
  have hv := hv0.keep fun q hq ↦ b.made.std q hq.std
  have rst : ∀ {o w y : Nat}, 8 ≤ o → o + w ≤ 48 → WordAt d0 (t + BitVec.ofNat 64 o) w y →
      WordAt st.data.dmem (t + BitVec.ofNat 64 o) w y := fun {o w y} h1 h2 hw ↦ hw.of_agree fun j hj ↦ b.made.rest _ (by
    rw [addr_add, show t + BitVec.ofNat 64 (o + j) = t + 8#64 + BitVec.ofNat 64 (o + j - 8) from by
      rw [show t + 8#64 = t + BitVec.ofNat 64 8 from rfl, addr_add, show 8 + (o + j - 8) = o + j by omega]]
    exact inRange_ofNat (by omega) (by omega))
  have a0 : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l spawnDefaultStack f σ1 R st.data :=
    ⟨b.turn, b.words, ⟨b.made.start, b.made.clos, b.made.pack, hth.align, b.made.strong,
      rst (o := 8) (by decide) (by decide) hth.weak, rst (o := 24) (by decide) (by decide) hth.name,
      rst (o := 32) (by decide) (by decide) hth.len, hth.name0, hth.len1, rst (o := 40) (by decide) (by decide) hth.parker⟩,
      b.r12, b.r13, b.r14, b.rbx⟩
  -- `pthread_attr_init`
  have hfo := b.turn.frame_out h b.rsp (o := 248) (n := 56) (by decide) (by decide) (by decide)
  refine H.init b.pc b.ret (Spec.apply (H.libc.attrInit σ1) b.pc ⟨(b.turn.entry (take := []) h hs b.rsp).1, by
    rw [b.rdi]; exact hfo.1, by rw [b.rdi]; exact hfo.2, by rw [b.rdi]; exact fb_al h (by decide) (by decide)⟩) fun st1 ⟨hpc1, hr1, ho, hinit⟩ ↦ .inr ⟨hpc1.trans b.ret, hr1, ?_⟩
  rw [b.rdi] at ho hinit
  obtain ⟨σ2, R2, a1, hv1, hsv1, -⟩ := a0.call h hs hv b.rsp ho fun _ hq ↦ hq
  have hbp1 : reg st1.data .rbp = BitVec.ofNat 64 (i + 1) := (hsv1 .rbp rfl).trans b.rbp
  have hsp1 : rspOf st1.data = fb m + 8#64 := by rw [hr1, b.rsp]
  -- its result, and `DLSYM`
  have hdm : (addrOf minStackDlsymLabel, 8) ∈ spawnStatics tb := by simp [spawnStatics]
  have hUd : ∀ b ∈ [(addrOf minStackDlsymLabel, 8)], b ∈ spawnStatics tb ∧ 0 < b.2 := fun b hb ↦ by
    rw [List.mem_singleton] at hb; subst hb; exact ⟨hdm, show 0 < 8 by decide⟩
  obtain ⟨g, hg, hgc⟩ := hv1.dlsym
  let env1 : Env := Env.ofMachine st1.data [(fb m, 744), (addrOf minStackDlsymLabel, 8)]
    (fun j ↦ if j = 0 then reg st1.data .rax else g) 0
  have hm1 : Match env1 a1S st1.data := by
    have hb : Match env1 (init [744, 8] [(.rsp, .ptr 0 8), (.rax, .var 0)] [(minStackDlsymLabel, 1)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp1.trans (rsp8 rfl).symm, rfl, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    exact hb.withKnownBytes (known_word (x := g.toNat) (wz hg) (by decide) (ofNat_toNat64 g).symm)
  refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs (hpc1.trans b.ret) a1 tA1 (env := env1)
    (Us := [(addrOf minStackDlsymLabel, 8)]) (Rs := []) rfl rfl (fun _ ↦ rfl) (fun r _ h ↦ h) hUd
    (List.pairwise_singleton _ _) nofun hm1 (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl | rfl | rfl <;> trivial) rfl tA1_ok tA1_keep) fun st2 ⟨lf, hlf, hh, ha, hb, hso⟩ ↦ ?_
  have hdl : ∀ S ∈ [tA1.S0, tA1.S1, tA1.S2, tA1.S2], Match env1 S st2.data → StdVals 2 tb st2.data.dmem := fun S hS hm2 ↦
    vals_dlsym hs hso hv1 ⟨g, by
      have := word_kept hm2 (r := 1) (o := 0) (n := 8) rfl (by decide) (tA1_dl S hS) (wz hg)
      rwa [BitVec.add_zero] at this, hgc⟩
  -- the attributes are initialized where the result is `0`
  have hI : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st1.data .rax) (reg st1.data .rax)) (BitVec.ofNat 64 0)) =
      false → A.Init st2.data.dmem (fb m + BitVec.ofNat 64 248) := fun hc ↦ by
    rw [test32, Bool.not_eq_false', decide_eq_true_eq] at hc
    exact A.init_frame _ _ _ (hinit hc) hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · -- `pthread_attr_init` failed
    have hc : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st1.data .rax) (reg st1.data .rax)) (BitVec.ofNat 64 0)) = true := hh.2.1.1
    rw [test32, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact .done _ (.inl ⟨hc, hh.2.2, site8 h.rtp
      ((hh.1.regs _ _ tA1_regs.1).trans (rsp8 rfl)) fun q ho hq ↦ hh.1.kept_ro
        (a1.turn.wfs h hs (env := env1) (Us := [(addrOf minStackDlsymLabel, 8)]) (Rs := []) rfl rfl (fun r _ h ↦ h)
          (fun b hb ↦ ⟨.inr (hUd b hb).1, (hUd b hb).2⟩) (List.pairwise_singleton _ _) nofun) q
          (a1.turn.fr.off q ho hq)⟩)
  · -- no function: `16384`
    refine .done _ (.inr ?_)
    obtain ⟨g13, gsp⟩ := tA1_r13 tA1.S1 (by simp)
    exact ask_size H h hs hh.2.2 ((hh.1.regs _ _ gsp).trans (rsp8 rfl)) (hdl _ (by simp) hh.1) (hI hh.2.1.2.1) (by decide)
      (by rw [show reg st2.data .rcx = BitVec.ofNat 64 16384 from hh.1.regs _ _ tA1_regs.2.1]; decide)
      (ha ((hh.1.regs _ _ g13).trans hbp1)) hX'
  · -- not asked yet: `dlsym`
    refine .done _ (.inr ?_)
    obtain ⟨g13, gsp⟩ := tA1_r13 tA1.S2 (by simp)
    have a2 := ha ((hh.1.regs _ _ g13).trans hbp1)
    have hv2 := hdl _ (by simp) hh.1
    have hI2 := hI hh.2.1.2.2.1
    have hsp2 : rspOf st2.data = fb m + 8#64 := (hh.1.regs _ _ gsp).trans (rsp8 rfl)
    have hsl := H.slots "dlsym" (by simp)
    refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs hh.2.2 a2 tA2
      (env := { Env.ofMachine st2.data [(fb m, 744), (gotAddr "dlsym", 8)] (fun _ ↦ 0) (Host.addrOf (k + 599)).toBitVec with
        roRegions := [1] }) (Us := []) (Rs := [(gotAddr "dlsym", 8)]) rfl rfl (fun _ ↦ rfl)
      (fun r h1 h2 ↦ ro_one (n := 1) h1 h2) nofun .nil (fun r hr ↦ by
        rw [List.mem_singleton] at hr; subst hr; exact hsl.1) (slot_match hsl a2.turn hsp2 trivial) (by
        intro lf hlf
        simp only [List.mem_singleton] at hlf
        subst hlf; rfl) rfl tA2_ok fun S hS r hr ↦ tA2_keep S hS r (List.mem_cons_of_mem _ hr))
      fun st3 ⟨lf, hlf, hh3, ha3, hb3, hso3⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨f1, f2, f3⟩ := tA2_regs
    have a3 := ha3 ((hh3.1.regs _ _ (tA2_keep _ (by simp) .r13 (by simp))).trans a2.r13)
    have hr3 : rspOf st3.data = fb m := (hh3.1.regs _ _ f1).trans (ptr0_eval _ 0)
    have hsi3 : reg st3.data .rsi = addrOf minStackNameLabel := hh3.1.regs _ _ f3
    refine Eventually.bind (Spec.apply (H.libc.dlsym σ2) hh3.2.2.1 ⟨(a3.turn.entry (take := []) h hs hr3).1,
      hh3.1.regs _ _ f2, by rw [hsi3]; exact a3.turn.ro_bytes h hr3 H.dlName, fun j hj ↦ by
        rw [hsi3, a3.turn.ro_keep H.dlName (inRange_ofNat hj (Nat.lt_trans (show j < 23 from hj) (by decide)))]
        exact H.dlBytes j hj⟩)
      fun st4 ⟨hpc4, hr4, ho4, hax4⟩ ↦ ?_
    obtain ⟨σ4, R4, a4, hv4, hsv4, hf4⟩ := a3.call h hs (vals_same hs hso3 (fun _ _ ↦ not_inBlks_nil) hv2) hr3 ho4
      fun _ h ↦ h.elim
    have hI4 : A.Init st4.data.dmem (fb m + BitVec.ofNat 64 248) := A.init_frame _ _ _ (A.init_frame _ _ _ hI2 hb3)
      fun j hj ↦ hf4 _ (by rw [addr_add]; exact inRange_ofNat (by have : j < 56 := hj; omega) (by have : j < 56 := hj; omega)) id
    let env3 : Env := Env.ofMachine st4.data [(fb m, 744), (addrOf minStackDlsymLabel, 8)] (fun _ ↦ reg st4.data .rax) 0
    refine Eventually.bind (attr_walk (x' := BitVec.ofNat 64 (i + 1)) H.placed h hs (hpc4.trans hh3.2.2.2) a4 tA3
      (env := env3) (Us := [(addrOf minStackDlsymLabel, 8)]) (Rs := []) rfl rfl (fun _ ↦ rfl) (fun r _ h ↦ h) hUd
      (List.pairwise_singleton _ _) nofun (match_ofMachine ⟨rfl, rfl, trivial⟩
        ⟨(hr4.trans (congrArg (· + 8#64) hr3)).trans (rsp8 rfl).symm, rfl, trivial⟩ ⟨rfl, trivial⟩ trivial trivial) (by
        intro lf hlf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl <;> trivial) rfl tA3_ok
        fun S hS r hr ↦ tA3_keep S hS r (List.mem_cons_of_mem _ hr)) fun st5 ⟨lf, hlf, hh5, ha5, hb5, hso5⟩ ↦ ?_
    have hv5 : ∀ S ∈ [tA3.S0, tA3.S0], Match env3 S st5.data → StdVals 2 tb st5.data.dmem := fun S hS hm5 ↦
      vals_dlsym hs hso5 hv4 ⟨reg st4.data .rax, by
        have := wordAt_leaf hm5 (r := 1) (o := 0) (n := 8) (v := .var 0) rfl (by decide) (by decide) (BitVec.isLt _)
          (ofNat_toNat64 (reg st4.data .rax)).symm (tA3_dl S hS)
        rwa [BitVec.add_zero] at this, hax4.imp_right .inr⟩
    obtain ⟨j1, j2, j3, j4⟩ := tA3_regs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · have hc : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st4.data .rax) (reg st4.data .rax))
        (BitVec.ofNat 64 0)) = true := hh5.2.1.1
      rw [test64, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      have hax5 : reg st5.data .rax = reg st4.data .rax := hh5.1.regs _ _ j2
      exact call_min H h hs hh5.2.2 ((hh5.1.regs _ _ j1).trans (rsp8 rfl)) (hv5 _ (by simp) hh5.1)
        (A.init_frame _ _ _ hI4 hb5) (by decide) (hax5.trans (hax4.resolve_left hc)) (by rw [hax5]; exact hc)
        (ha5 ((hh5.1.regs _ _ (tA3_keep _ (by simp) .r13 (by simp))).trans a4.r13)) hX'
    · exact ask_size H h hs hh5.2.2 ((hh5.1.regs _ _ j3).trans (rsp8 rfl)) (hv5 _ (by simp) hh5.1)
        (A.init_frame _ _ _ hI4 hb5) (by decide)
        (by rw [show reg st5.data .rcx = BitVec.ofNat 64 16384 from hh5.1.regs _ _ j4]; decide)
        (ha5 ((hh5.1.regs _ _ (tA3_keep _ (by simp) .r13 (by simp))).trans a4.r13)) hX'
  · -- found at an earlier spawn
    refine .done _ (.inr ?_)
    obtain ⟨g13, gsp⟩ := tA1_r13 tA1.S2 (by simp)
    have h1 : CmpOp.apply .eq .W64 g (BitVec.ofNat 64 1) = false := hh.2.1.1
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 g g) (BitVec.ofNat 64 0) = false := hh.2.1.2.1
    rw [eq_apply, beq_eq_false_iff_ne] at h1
    rw [test64, decide_eq_false_iff_not] at h0
    have hax2 : reg st2.data .rax = g := hh.1.regs _ _ tA1_regs.2.2
    exact call_min H h hs hh.2.2 ((hh.1.regs _ _ gsp).trans (rsp8 rfl)) (hdl _ (by simp) hh.1) (hI hh.2.1.2.2.1) (by decide)
      (hax2.trans ((hgc.resolve_left h0).resolve_left h1)) (by rw [hax2]; exact h0)
      (ha ((hh.1.regs _ _ g13).trans hbp1)) hX'

end Turn

end

#guard_axioms to_create

end ProverAsm.Runtime.X64.PoolInit
