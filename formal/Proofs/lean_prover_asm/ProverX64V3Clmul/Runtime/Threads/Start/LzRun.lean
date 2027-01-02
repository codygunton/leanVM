import ProverX64V3Clmul.Runtime.Threads.Start.LzCalls

/-!
# `LazyKey::lazy_init` in the run, piece by piece (threads, a thread's start)

`thread_start` calls `lazy_init` at 90 (`StartAt.at90`) with its return address at `sp - 80`, so `lazy_init`'s frame
is the 48 bytes at `sp - 120` (`LazyInit.LAt`) and its calls enter at RSP `sp - 128`. The pieces here take a thread
in `lazy_init` from one of its places to the next, as runs of the start up to `M` (`Start/Stage17.lean` chains them
to `adv_at90`):

- `lz_walk`: a walk on a frame of the start's stack from `lazy_init`'s directives (`LSegs`' runs), under the guard's
  states off the C library's places (`Guard.prog`), so each of the thread's steps keeps the library's state;
- `lz_fn`: the load of `DTORS`' destructor word (5, 14: `LazyInit.fn_run`), a read of an image word;
- `lz_call`: a call of the C library at `lazy_init`'s frame (the call instruction through the GOT by `got_upto_st`,
  then `lcall_upto_w`), back at the next directive on the view; `lz_create` and `lz_delete` are
  `pthread_key_create` (8, 17) and `pthread_key_delete` (22, 33) by it, with their contracts' guarantees on the
  run's library states (`create_post`, `delete_post`).

What they carry (`LzFacts`): the facts of `StartAt.at90` that hold at every place of `lazy_init` (the stage's
memory facts, R14, R15, DF). The keys that `lazy_init` makes stay live while the thread's own steps keep them
(`KeysKept`) and the others hold them (`KeysHeld`, `made_live`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)
open ProverAsm.Threads.Start.LazyInit (LAt LEntry LRet)

/-! ## Keys across the thread's own steps -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {i : Nat} {K : G → Nat → Prop}

/-- **Thread `i`'s own steps from `a` up to `b` keep the key `v` live**: each of its steps there from a library state
in which `v` is live leaves `v` live. -/
def KeysKept (r : Run (arch lib Call Spawn)) (i : Nat) (K : G → Nat → Prop) (a b v : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → Lift.IS r i k → K (r.s k).lib v → K (r.s (k + 1)).lib v

theorem KeysKept.trans {a b c v : Nat} (h₁ : KeysKept r i K a b v) (h₂ : KeysKept r i K b c v) :
    KeysKept r i K a c v := fun k h1 h2 hIS hk ↦
  (Nat.lt_or_ge k b).elim (fun h ↦ h₁ k h1 h hIS hk) fun h ↦ h₂ k h h2 hIS hk

/-- Steps that keep the library's state keep every key. -/
theorem KeysKept.of_lib {a b v : Nat}
    (h : ∀ k, a ≤ k → k < b → Lift.IS r i k → (r.s (k + 1)).lib = (r.s k).lib) : KeysKept r i K a b v :=
  fun k h1 h2 hIS hk ↦ by rw [h k h1 h2 hIS]; exact hk

/-- No step, nothing to keep. -/
theorem KeysKept.of_wait {a b v : Nat} (h : ∀ k, a ≤ k → k < b → ¬ Lift.IS r i k) : KeysKept r i K a b v :=
  fun k h1 h2 hIS ↦ absurd hIS (h k h1 h2)

/-- Fewer steps. -/
theorem KeysKept.le {a b b' v : Nat} (h : KeysKept r i K a b v) (hb : b' ≤ b) : KeysKept r i K a b' v :=
  fun k h1 h2 ↦ h k h1 (by omega)

/-- One more step, which keeps the key. -/
theorem KeysKept.snoc {a b v : Nat} (h : KeysKept r i K a b v)
    (hb : Lift.IS r i b → K (r.s b).lib v → K (r.s (b + 1)).lib v) : KeysKept r i K a (b + 1) v :=
  fun k h1 h2 hIS hk ↦ (Nat.lt_or_ge k b).elim (fun h' ↦ h k h1 h' hIS hk) fun h' ↦ by
    obtain rfl : k = b := by omega
    exact hb hIS hk

/-- **A key thread `i` made stays live** (`keys_span`): made live by its step at `c` (not live before), it is live up
to `b` when the thread's own steps from `c + 1` up to `b` keep it, the others' moves by `KeysHeld`. -/
theorem made_live {n M : Nat} (hkh : KeysHeld r i K n M) {v c b : Nat} (hnc : n ≤ c) (hIS : Lift.IS r i c)
    (hnot : ¬ K (r.s c).lib v) (hmade : K (r.s (c + 1)).lib v) (hbM : b ≤ M) (hk : KeysKept r i K (c + 1) b v) :
    ∀ j', c < j' → j' ≤ b → K (r.s j').lib v :=
  keys_span r i n hkh hnc hIS hnot (a := c + 1) (Nat.lt_succ_self c) hbM
    (fun j' h1 h2 ↦ by
      obtain rfl : j' = c + 1 := by omega
      exact hmade) hk

/-- **A key thread `i` made stays made and held** (`MadeHeld`, from `a` up to `b`): its own steps keep it live
(`KeysKept`), the others' moves by `KeysHeld`. -/
theorem madeHeld_span {n M : Nat} (hkh : KeysHeld r i K n M) {v a b : Nat} (hna : n ≤ a) (hbM : b ≤ M)
    (hk : KeysKept r i K a b v) (h : MadeHeld r i K n a v) : ∀ e, a + e ≤ b → MadeHeld r i K n (a + e) v
  | 0, _ => h
  | e + 1, hb => by
    obtain ⟨j, hj1, hj2, hISj, hnot, hheld⟩ := madeHeld_span hkh hna hbM hk h e (by omega)
    have hK : K (r.s (a + e + 1)).lib v := by
      by_cases hIS : Lift.IS r i (a + e)
      · exact hk (a + e) (by omega) (by omega) hIS (hheld _ hj2 (Nat.le_refl _))
      · exact hkh (a + e) (by omega) (by omega) hIS v ⟨j, hj1, hj2, hISj, hnot, hheld⟩
    refine ⟨j, hj1, by omega, hISj, hnot, fun j' h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge j' (a + (e + 1)) with h | h
    · exact hheld j' h1 (by omega)
    · rw [show j' = a + e + 1 by omega]; exact hK

/-- **The key `lazy_init` leaves in RAX stays live** (at `k`): a key thread `i` made and holds (`MadeHeld`, its
install won), or the nonzero word in `DTORS` on its view, which `DtorsKey` keeps live (another thread's install won).
-/
def KeyOn (r : Run (arch lib Call Spawn)) (i : Nat) (K : G → Nat → Prop) (n k v : Nat) : Prop :=
  MadeHeld r i K n k v ∨ ∃ w, w ≠ 0 ∧ v = w % 2 ^ 32 ∧
    WordAt ((r.s k).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 w ∧ DtorsKey r i K n k

theorem KeyOn.live {n k v : Nat} (h : KeyOn r i K n k v) : K (r.s k).lib v := by
  rcases h with ⟨_, _, hjk, _, _, hheld⟩ | ⟨w, hw0, rfl, hw, hd⟩
  · exact hheld k hjk (Nat.le_refl _)
  · exact (hd w hw0 hw).1

/-- **`KeyOn` along the start** (from `a` up to `b`): the others' moves by `KeysHeld` and `DtorsOthers`, thread `i`'s
steps by `OwnOn` and, for a key it made, `KeysKept`. -/
theorem KeyOn.span {F : BitVec 64 → Prop} {B : G → BitVec 64 → Nat → Prop} {box : BitVec 64} {n M : Nat}
    (hkh : KeysHeld r i K n M) (hdo : DtorsOthers r i F K n M) {v a b : Nat} (hna : n ≤ a) (hbM : b ≤ M)
    (hq : Lift.Quiet r i F n b) (hown : OwnOn r i K B box n a b) (hk : KeysKept r i K a b v)
    (h : KeyOn r i K n a v) : ∀ e, a + e ≤ b → KeyOn r i K n (a + e) v := fun e he ↦ by
  rcases h with hm | ⟨w, hw0, hv, hw, hd⟩
  · exact .inl (madeHeld_span hkh hna hbM hk hm e he)
  · obtain ⟨hd', hw'⟩ := dtorsKey_span hdo hna hbM hq hown hd e he
    exact .inr ⟨w, hw0, hv, hw' w hw0 hw, hd'⟩

end

/-! ## What `lazy_init`'s pieces carry -/

section
variable [Host] {L : PoolLayout} {i : Nat} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- **What holds at each place of `lazy_init`** (`u` the thread's data there): the memory facts of
`StartAt.at90` (the stage's common facts, the box, `SPAWN_HOOKS`' words, the worker's record), R14 the thread's
block and R15 the handle (`lazy_init` saves neither, and `thread_start` holds them), DF clear. -/
structure LzFacts (L : PoolLayout) (i : Nat) (rt : Runtime) (sp box tp dp p wp np : BitVec 64) (nl num : Nat)
    (u : MachineData) : Prop where
  common : StartCommon rt sp (L.tb i) tp p wp np nl u.dmem
  boxW : StartBox u.dmem box tp dp p num
  hooks : HooksTls u.dmem (L.tb i)
  record : StartRecord u.dmem p wp num
  r14 : reg u .r14 = (L.tb i)
  r15 : reg u .r15 = tp
  df : u.df = false

/-- The box is off `DTORS`' 8 bytes (`StartWordsApart.reads`; `Stage13.dtors_box` the other way). -/
theorem box_dtors (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num) :
    ∀ q, InRange box 24 q → ¬ InRange (addrOf dtorsKeyLabel) 8 q := fun q hq hd ↦
  (hwa.reads [(addrOf dtorsKeyLabel, 8)] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _
    List.mem_cons_self q hd).1 hq

/-- **`LzFacts` carried to `u'`**, which keeps the kept bytes off the stack, the `errno` word and `DTORS`, holds the
stack, the count and `DTORS` mapped, and R14, R15 and DF. -/
theorem LzFacts.tr (htls : StartTlsIn L i (L.tb i))
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num) {u u' : MachineData}
    (h : LzFacts L i rt sp box tp dp p wp np nl num u)
    (hoff : ∀ q, KO L i box tp dp p wp np nl num q →
      ¬ (InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange (addrOf dtorsKeyLabel) 8 q) →
      u'.dmem.get? q = u.dmem.get? q)
    (hmap : Mapped u'.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)) (hcnt : Mapped u'.dmem tp 8)
    (hD : Mapped u'.dmem (addrOf dtorsKeyLabel) 8) (h14 : reg u' .r14 = reg u .r14) (h15 : reg u' .r15 = reg u .r15)
    (hdf : u'.df = u.df) : LzFacts L i rt sp box tp dp p wp np nl num u' := by
  have hX := factsOff_lz hwa
  have hXt : ∀ w ∈ startTlsWords, ∀ q, InRange (blockOf (L.tb i) (addrOf w.1)) w.2 q →
      ¬ (InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange (addrOf dtorsKeyLabel) 8 q) := fun w hw q hq hx ↦
    hx.elim ((errno_pairs hwa).1 w hw q hq) (hwa.tls_dtors w hw q hq)
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have htm : ∀ w ∈ startTlsWords, Mapped u'.dmem (blockOf (L.tb i) (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (h.common.tlsMap w hw).1 (by have := (h.common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  exact ⟨common_trX hX hoff h.common htm hmap hcnt hD,
    box_trX hX hoff (fun q hq hx ↦ hx.elim (errno_box hwa q hq) (box_dtors hwa q hq)) h.boxW,
    ⟨wa_tr h.hooks.1 (by decide) fun q hq ↦ hoff q (ko_tls (htls _ hh0 q (in_wide hq (by decide))))
        (hXt _ hh0 q (in_wide hq (by decide))),
      wa_tr h.hooks.2 (by decide) fun q hq ↦
        hoff q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))
          (hXt _ hh0 q (in_sub (o := 8) hq (by decide) (by decide)))⟩,
    record_trX hX hoff h.record, h14.trans h.r14, h15.trans h.r15, hdf.trans h.df⟩

/-- **`LzFacts` carried to `u'` of the same memory.** -/
theorem LzFacts.same (htls : StartTlsIn L i (L.tb i))
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num) {u u' : MachineData}
    (h : LzFacts L i rt sp box tp dp p wp np nl num u) (hm : ∀ q, u'.dmem.get? q = u.dmem.get? q)
    (h14 : reg u' .r14 = reg u .r14) (h15 : reg u' .r15 = reg u .r15) (hdf : u'.df = u.df) :
    LzFacts L i rt sp box tp dp p wp np nl num u' :=
  h.tr htls hwa (fun q _ _ ↦ hm q) (fun j hj ↦ by rw [hm]; exact h.common.stack.mapped j hj)
    (fun j hj ↦ by rw [hm]; exact h.common.handle.cnt j hj) (fun j hj ↦ by rw [hm]; exact h.common.dtors j hj)
    h14 h15 hdf

/-- **`LzFacts` carried across a frame walk** (`u'` as `u` outside the frame, which is in the start's stack region and
mapped on `u'`). -/
theorem LzFacts.frame (htls : StartTlsIn L i (L.tb i))
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {b : BitVec 64} {len : Nat}
    (hfr : ∀ q, InRange b len q → StackReg rt sp q) {u u' : MachineData}
    (h : LzFacts L i rt sp box tp dp p wp np nl num u) (hso : SameOutside u.dmem u'.dmem (InRange b len))
    (hfm : Mapped u'.dmem b len) (h14 : reg u' .r14 = reg u .r14) (h15 : reg u' .r15 = reg u .r15)
    (hdf : u'.df = u.df) : LzFacts L i rt sp box tp dp p wp np nl num u' :=
  h.tr htls hwa (fun q hq _ ↦ hso q fun hf ↦ hap q hq.2 (hfr q hf)) (fun j hj ↦ by
      by_cases hf : InRange b len (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
      · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
        rw [he]; exact hfm _ hlt
      · rw [hso _ hf]; exact h.common.stack.mapped j hj)
    (mp_tr h.common.handle.cnt (by decide) fun q hq ↦
      hso q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf))
    (mp_tr h.common.dtors (by decide) fun q hq ↦ hso q fun hf ↦ hap q (off_dtors hq) (hfr q hf)) h14 h15 hdf

end

/-- **The words `thread_start` needs back from `lazy_init`'s frame at `fb`**: the saved RBX (`x`) and RBP (`y`) at
`fb + 24` and `fb + 32`, and the return address's word (`ret`) at `fb + 40`. -/
def LzFrame (fb x y : BitVec 64) (ret : Nat) (d : DataMem) : Prop :=
  WordAt d (fb + BitVec.ofNat 64 24) 8 x.toNat ∧ WordAt d (fb + BitVec.ofNat 64 32) 8 y.toNat ∧
    WordAt d (fb + BitVec.ofNat 64 40) 8 ret

theorem LzFrame.tr {fb x y : BitVec 64} {ret : Nat} {d d' : DataMem} (h : LzFrame fb x y ret d)
    (hd : ∀ q, InRange (fb + BitVec.ofNat 64 24) 24 q → d'.get? q = d.get? q) : LzFrame fb x y ret d' :=
  ⟨wa_tr h.1 (by decide) fun q hq ↦ hd q (in_wide hq (by decide)),
    wa_tr h.2.1 (by decide) fun q hq ↦ hd q (in_sub2 (o := 24) (o' := 32) hq (by decide) (by decide) (by decide)),
    wa_tr h.2.2 (by decide) fun q hq ↦ hd q (in_sub2 (o := 24) (o' := 40) hq (by decide) (by decide) (by decide))⟩

/-- The return address is the word at RSP, where it is mapped. -/
theorem retOf_wordOf {m : MachineData} (h : Mapped m.dmem (rspOf m) 8) :
    retOf m = Int64.ofBitVec (BitVec.ofNat 64 (wordOf m.dmem (rspOf m) 8)) :=
  LibcWitness.retOf_word ⟨h, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 _ _)]⟩

/-- A byte in the `n` bytes from a call site's RSP is not in the call's stack (`callStk`, below RSP). -/
theorem not_callStk {u : MachineData} {Bu n : Nat} {q : BitVec 64} (hB : Bu + 8 ≤ (rspOf u).toNat)
    (hn : (rspOf u).toNat + n ≤ 2 ^ 64) (hq : InRange (rspOf u) n q) : ¬ callStk u Bu q := by
  unfold callStk InRange at *
  bv_omega

/-- A key word of `lazy_init`'s frame (`keyAt`), holding `key`: the register's value is `key`, below `2 ^ 32`. -/
theorem keyAt_eq {d : DataMem} {fb : BitVec 64} {off key : Nat} (h : WordAt d (fb + BitVec.ofNat 64 off) 4 key) :
    LazyInit.keyAt d fb off = BitVec.ofNat 64 key ∧ key < 2 ^ 32 :=
  ⟨by unfold LazyInit.keyAt; rw [h.2], h.2 ▸ wordOf_lt4 _ _⟩

/-- A key below `2 ^ 32` is its register's low 32 bits. -/
theorem low32_ofNat {key : Nat} (h : key < 2 ^ 32) : ((BitVec.ofNat 64 key).setWidth 32).toNat = key := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- The low 32 bits, zero-extended, have the same low 32 bits. -/
theorem low32_ext (x : BitVec 64) : ((x.setWidth 32).setWidth 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- A part of the start's stack holds no byte of the runtime's GOT slots. -/
theorem gotApart_sub [Kraken.Labels] {rt : Runtime} {sp a : BitVec 64} {len : Nat} (h : StackGotApart rt sp)
    (ha : ∀ q, InRange a len q → StackReg rt sp q) : GotApart a len :=
  fun l hl j hj hq ↦ h l hl j hj (ha _ hq)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop}

/-- The start ended between `m'` and `M`, so between any earlier `m` and `M`. -/
theorem EndBy.mono {r : Run (arch lib Call Spawn)} {i n : Nat} {F : BitVec 64 → Prop} {sp tb p wp tp : BitVec 64}
    {x0 num m m' M : Nat} (h : EndBy r i n F sp tb p wp tp x0 num m' M) (hm : m ≤ m') :
    EndBy r i n F sp tb p wp tp x0 num m M :=
  let ⟨n', h1, rest⟩ := h
  ⟨n', Nat.le_trans hm h1, rest⟩

/-- A position's state is related to the view at its moment by the rely. -/
theorem SPos.rel {r : Run (arch lib Call Spawn)} {i n : Nat} {tb : BitVec 64} {F Rd : BitVec 64 → Prop}
    {s : MachineState} {m : Nat} (h : SPos r i n tb F Rd R s m) :
    R s.data.dmem ((r.s m).view (arch lib Call Spawn) i) := by
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR⟩, -, -⟩, -⟩ := h
  exact hR

end

/-! ## The pieces -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hlib : TextOk lib)
  {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
  {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
  {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
  (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
  (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
  (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
  (htls : StartTlsIn L i (L.tb i)) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
  (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
  {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
  (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
  (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
  (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q) (hgot : StackGotApart rt sp)

include hsys hsp hlib hy hFW hstk hap hG hI hcnt hown in
/-- **A walk on a frame of the start's stack from `lazy_init`'s directives, up to `M`**: the start runs at `M`, or at
`m'` it stands at the walk's end, the memory as at `u` outside the frame, the count carried, `DTORS` still set if
it was, and each of the thread's steps kept every live key (none is at a place of the C library), so `OwnOn`, the
thread standing at states of the guard's `Inv`. -/
theorem lz_walk {b : BitVec 64} {len : Nat} (hfr : ∀ q, InRange b len q → StackReg rt sp q)
    {Q : MachineState → Prop} {u : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange b len) (InRange b len) Host.exe s P ∧ LzPc s.pc) Q u)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' u', m ≤ m' ∧ m' ≤ M ∧ Q u' ∧ SameOutside u.data.dmem u'.data.dmem (InRange b len) ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (2 + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ v, KeysKept r i K m m' v) ∧ (∀ k, m ≤ k → k < m' → StandsAt r i Inv k) ∧
        OwnOn r i K B box n m m' := by
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (Ok₀ := LzPc) (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.lazy s h, not_lib_lz hlib h⟩) (eventually_keepOk h) hp hmM hc with
    hrun | ⟨m', u', hm, hm', ⟨hQ, hso⟩, hp', hc', hd', hst, hdk⟩
  · exact .inl hrun
  exact .inr ⟨m', u', hm, hm', hQ, hso, hp', hc', hd', fun _ ↦
    KeysKept.of_lib (nolib_keep hsys hsp r i (fun _ h ↦ h.2) hst),
    fun k h1 h2 ↦ let ⟨t, ht, hi⟩ := hst k h1 h2; ⟨t, ht, hi.1⟩, ownOn_pure hsys hsp hst hdk⟩

include hsys hsp hlib hy hG hI hcnt hown in
/-- **The load of `DTORS`' destructor word** (5 or 14, `LazyInit.fn_run`; the word is an image word, kept): the start
runs at `M`, or at `m'` it stands at the next directive, every register but RSI, DF and the memory as at `u`, the
count carried, `DTORS` still set if it was, every live key kept, `OwnOn`, the thread at states of `Inv`. -/
theorem lz_fn (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) {kl j : Nat}
    (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl) (hj : j = 5 ∨ j = 14) {u : MachineState}
    {m : Nat} (hpc : u.pc = Host.addrOf (kl + j)) (hmf : Mapped u.data.dmem (addrOf dtorsKeyLabel + 8#64) 8)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' u', m ≤ m' ∧ m' ≤ M ∧ u'.pc = Host.addrOf (kl + (j + 1)) ∧
        (∀ g, g ≠ .rsi → reg u'.data g = reg u.data g) ∧ u'.data.df = u.data.df ∧
        (∀ q, u'.data.dmem.get? q = u.data.dmem.get? q) ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (2 + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ v, KeysKept r i K m m' v) ∧ (∀ k, m ≤ k → k < m' → StandsAt r i Inv k) ∧
        OwnOn r i K B box n m m' := by
  have hnw : NoWrap (addrOf dtorsKeyLabel + 8#64) 8 := by
    have := (addrOf dtorsKeyLabel).isLt
    unfold NoWrap; bv_omega
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (a := addrOf dtorsKeyLabel + 8#64) (len := 8)
      (fun q hq ↦ (ko_img (L := L) (i := i) (box := box) (tp := tp) (dp := dp) (p := p) (wp := wp) (np := np)
        (nl := nl) (num := num) (.inr (.inr (.inr (.inr (.inr hq)))))).1) (Ok₀ := LzPc) (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.lazy s h, not_lib_lz hlib h⟩) (LazyInit.fn_run hpl hj hpc hmf hnw) hp hmM hc with
    hrun | ⟨m', u', hm, hm', ⟨hpc', -, hrg, hdf, hmem⟩, hp', hc', hd', hst, hdk⟩
  · exact .inl hrun
  exact .inr ⟨m', u', hm, hm', hpc', hrg, hdf, hmem, hp', hc', hd', fun _ ↦
    KeysKept.of_lib (nolib_keep hsys hsp r i (fun _ h ↦ h.2) hst),
    fun k h1 h2 ↦ let ⟨t, ht, hi⟩ := hst k h1 h2; ⟨t, ht, hi.1⟩, ownOn_pure hsys hsp hst hdk⟩

include hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hnr hown in
/-- **A call of the C library at `lazy_init`'s frame, up to `M`** (at its directive `j`, `LAt`, the call instruction
through `l`'s GOT slot by `got_upto_st`, then the library's step `hstep` by `lcall_upto_w`, its named writes `Wn`
in the 8 bytes at `fb + 12`, where the keys go): the start runs at `M`, or at `m3 + 1` it stands on its view at
`j + 1`, with `LzFacts`, the count carried, `DTORS` still set if it was, the frame's bytes from `fb + 24` (the saved
words and the return address) and the callee-saved registers as at the call, every live key kept by the thread's
steps before the call's at `m3` (`OwnOn` up to `m3`, the thread at states of `Inv` up to `m3`, the call keeping
`DTORS`' bytes), and the call's guarantee `Q` on the run's library states around it and on the thread's state after
it, which is the state on the view. -/
theorem lz_call {kl j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl) {l : Label}
    {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code ProverX64V3Clmul.Runtime.LazyKeyLazyInit.jumpTargets
      [j + 1] j (cGot l 56 8) = some [⟨[], S', .call l (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ [j + 1]) (hls : l ∈ threadSyms ++ startRtSyms) (hl : lib (Kraken.label! l))
    (hlf : Kraken.label! l ≠ Kraken.label! glibcAlloc.free)
    {s1 : MachineState} {m1 : Nat} (hu : LAt kl (sp - 120#64) j s1)
    (hf : LzFacts L i rt sp box tp dp p wp np nl num s1.data)
    (hp1 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M)
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (2 + o m1))
    {Wn : BitVec 64 → Prop} (hWn : ∀ q, Wn q → InRange (sp - 120#64 + 12#64) 8 q)
    {Qp : MachineData → Prop}
    (hQp : ∀ m', Qp m' → (∀ r, calleeSaved r = true → reg m' r = reg s1.data r) ∧ m'.df = false ∧
      ∀ q, StkOf L i q → (s1.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    {Lw : G → Prop}
    (hstep : ∀ s2, CallEnd kl j (sp - 128#64) 56 8 (Kraken.label! l) s1 s2 →
      SiteOk L i rt (sp - 128#64) 56 8 s1 →
      Lift.StepAt lib Call Spawn (L.tb i) (callF F L i rt s1.data Wn) R (fun g ↦ (Lg g ∧ True) ∧ Lw g) s2
        (LibBack kl j rt.budget s1.data (StkOf L i) Wn Qp) ∧
      Lift.AtomAt lib Call (L.tb i) (callW L i box) (StartRd L i box tp dp p wp np nl num) R
        (fun g ↦ Lg g ∧ True) s2)
    (hlw : ∀ m2, m1 ≤ m2 → (∀ v, KeysKept r i K m1 m2 v) → ∀ k', m2 ≤ k' → k' ≤ M →
      (∀ j', m2 ≤ j' → j' < k' → ¬ Lift.IS r i j') → Lw (r.s k').lib)
    {Q : G → G → MachineState → Prop}
    (hQ : ∀ s2, CallEnd kl j (sp - 128#64) 56 8 (Kraken.label! l) s1 s2 → SiteOk L i rt (sp - 128#64) 56 8 s1 →
      ∀ g d, (Lg g ∧ True) → Lw g → R s2.data.dmem d → Call.call (L.tb i) g (view s2 d) (Q g)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 u, m1 ≤ m3 ∧ m3 < M ∧ LAt kl (sp - 120#64) (j + 1) u ∧
        LzFacts L i rt sp box tp dp p wp np nl num u.data ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u (m3 + 1) ∧
        u.data.dmem = (r.s (m3 + 1)).view (arch lib Call Spawn) i ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ q, InRange (sp - 120#64 + BitVec.ofNat 64 24) 24 q → u.data.dmem.get? q = s1.data.dmem.get? q) ∧
        (∀ g, calleeSaved g = true → reg u.data g = reg s1.data g) ∧
        (∀ v, KeysKept r i K m1 m3 v) ∧ (∀ k, m1 ≤ k → k ≤ m3 → StandsAt r i Inv k) ∧
        OwnOn r i K B box n m1 m3 ∧ DKept r i m3 (m3 + 1) ∧ n ≤ m3 ∧ Lift.IS r i m3 ∧
        ∃ l, Q (r.s m3).lib (r.s (m3 + 1)).lib l ∧ view l ((r.s (m3 + 1)).view (arch lib Call Spawn) i) = u ∧
          ∀ q, ¬ Call.own (r.s (m3 + 1)).lib q → u.data.dmem.get? q = l.data.dmem.get? q := by
  have hfb := stkFrame hf.common.stack (o := 128) (len := 56) (by decide) (by decide)
  have hlz := stkFrame hf.common.stack (o := 120) (len := 48) (by decide) (by decide)
  have hdeep : rspOf s1.data = sp - BitVec.ofNat 64 120 := hu.rsp
  have hrsp : rspOf s1.data = sp - 128#64 + BitVec.ofNat 64 8 := by rw [hdeep]; bv_omega
  -- the call instruction, at states off the C library's places
  rcases got_upto_st hsys hsp hlib hy hFW hstk hap hG.prog hcnt hown hpl (LazyInit.lzOk hpl) (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.lazy s h, not_lib_lz hlib h⟩) hfb.1 hfb.2.2 hw hcl (Nat.le_refl _) (by decide)
      hj hls hu.pc hrsp hfb.2.1 hf.common.image hf.common.rtGot hf.common.gotNoWrap hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, hce, hp2, hc2, hd2, hst2, hdk2⟩
  · exact .inl hrun
  have hKK2 : ∀ v, KeysKept r i K m1 m2 v := fun _ ↦
    KeysKept.of_lib (nolib_keep hsys hsp r i (fun _ h ↦ h.2) hst2)
  have hsite : SiteOk L i rt (sp - 128#64) 56 8 s1 :=
    siteOk_of hstk hf.common.stack hfb.1 hfb.2.2 (Nat.le_refl _) (by decide) hrsp hdeep (by decide) (by decide) hf.df
  -- the library's step
  rcases lcall_upto_w (Kx := fun _ ↦ True) (Lw := Lw) (Wn := Wn) (Qp := Qp) hsys hsp hy hstk hap hwa hG hI hcnt hnr
      hown hl hlf hfb.1 hfb.2.2 (Nat.le_refl _) (by decide) (e := 120) (by decide) (by decide) hrsp hdeep
      hf.common.stack hf.df hf.common.dtors hce hp2 hm2M hc2 (fun _ _ _ ↦ trivial)
      (fun q h ↦ .inl (hlz.1 q (in_sub (o := 12) (hWn q h) (by decide) (by decide)))) hQp (hstep s2 hce)
      (hlw m2 hm2 hKK2) with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, hstk3, hmap3, hc3, hd3, hD3, hst3, hdk3, hno3, hIS3, hlp3⟩
  · exact .inl hrun
  have hsv : ∀ g, calleeSaved g = true → reg s3.data g = reg s1.data g := (hQp _ hback.post).1
  have hlz3 := stkFrame (d := (r.s (m3 + 1)).view (arch lib Call Spawn) i)
    ⟨hmap3, hf.common.stack.noWrap, hf.common.stack.align⟩ (o := 120) (len := 48) (by decide) (by decide)
  have hfr3 : ∀ q, InRange (sp - 120#64 + BitVec.ofNat 64 24) 24 q →
      ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q := fun q hq ↦ by
    have hq48 : InRange (sp - 120#64) 48 q := in_sub (o := 24) hq (by decide) (by decide)
    refine hstk3 q (hstk q (hlz.1 q hq48))
      (not_callStk hsite.budget (by rw [hdeep]; exact hlz.2.2) (by rw [hdeep]; exact hq48)) fun hw ↦ ?_
    have h12 := hWn q hw
    have hn := hlz.2.2
    unfold InRange at hq h12
    bv_omega
  obtain ⟨l, hQl, hvl, hml⟩ := hlp3 Q (hQ s2 hce hsite)
  exact .inr ⟨m3, view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i), by omega, hm3M,
    ⟨hback.pc, hback.rsp.trans hu.rsp, (hsv .rbp rfl).trans hu.rbp, hlz3.2.1⟩,
    hf.tr htls hwa (fun q hq hx ↦ hoff3 q hq fun he ↦ hx (.inl he)) hmap3 hc3.1 hD3 (hsv .r14 rfl) (hsv .r15 rfl)
      ((hQp _ hback.post).2.1.trans hf.df.symm),
    hp3, rfl, hc3, fun h ↦ hd3 (hd2 h), hfr3, hsv, fun v ↦ (hKK2 v).trans (KeysKept.of_wait hno3),
    fun k h1 h2 ↦ (Nat.lt_or_ge k m2).elim (fun h ↦ let ⟨t, ht, hi⟩ := hst2 k h1 h; ⟨t, ht, hi.1⟩)
      fun h ↦ hst3 k h h2,
    (ownOn_pure hsys hsp hst2 hdk2).trans (OwnOn.of_wait hno3),
    fun k h1 h2 hIS ↦ hdk3 k (by omega) h2 hIS, by have := hp2.1.1.1; omega, hIS3, l, hQl, hvl, hml⟩

include hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hgot in
/-- **`pthread_key_create` at `lazy_init`'s `j`** (8 or 17, its out word RDI at `fb + off`), by `lz_call` with
`create_step` and `create_post`: the start runs at `M`, or at `m3 + 1` it stands on its view at `j + 1`, as
`lz_call` leaves it; every live key kept up to `m3 + 1`; on success (EAX `0`) the out word holds a key live after
the call, at `m3 + 1`, and not before, at `m3`; `OwnOn` up to `m3 + 1`, the thread at states of `Inv`. -/
theorem lz_create {kl j off : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl)
    {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code ProverX64V3Clmul.Runtime.LazyKeyLazyInit.jumpTargets
      [j + 1] j (cGot "pthread_key_create" 56 8) = some [⟨[], S', .call "pthread_key_create" (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ [j + 1]) (hoff : off = 12 ∨ off = 16)
    {s1 : MachineState} {m1 : Nat} (hu : LAt kl (sp - 120#64) j s1)
    (hrdi : reg s1.data .rdi = sp - 120#64 + BitVec.ofNat 64 off)
    (hf : LzFacts L i rt sp box tp dp p wp np nl num s1.data)
    (hp1 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M)
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (2 + o m1)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 u, m1 ≤ m3 ∧ m3 < M ∧ LAt kl (sp - 120#64) (j + 1) u ∧
        LzFacts L i rt sp box tp dp p wp np nl num u.data ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u (m3 + 1) ∧
        u.data.dmem = (r.s (m3 + 1)).view (arch lib Call Spawn) i ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ q, InRange (sp - 120#64 + BitVec.ofNat 64 24) 24 q → u.data.dmem.get? q = s1.data.dmem.get? q) ∧
        (∀ g, calleeSaved g = true → reg u.data g = reg s1.data g) ∧
        (∀ v, KeysKept r i K m1 (m3 + 1) v) ∧ n ≤ m3 ∧ Lift.IS r i m3 ∧
        ((reg u.data .rax).setWidth 32 = 0 → ∃ key, WordAt u.data.dmem (sp - 120#64 + BitVec.ofNat 64 off) 4 key ∧
          K (r.s (m3 + 1)).lib key ∧ ¬ K (r.s m3).lib key) ∧
        (∀ k, m1 ≤ k → k < m3 + 1 → StandsAt r i Inv k) ∧ OwnOn r i K B box n m1 (m3 + 1) := by
  have hls : "pthread_key_create" ∈ threadSyms ++ startRtSyms := by simp [threadSyms]
  have hlm : "pthread_key_create" ∈ startLabels := by simp [startLabels]
  have hl : lib (Kraken.label! "pthread_key_create") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hnw := hf.common.stack.noWrap
  unfold NoWrap at hnw
  have hlz := stkFrame hf.common.stack (o := 120) (len := 48) (by decide) (by decide)
  have hfb := stkFrame hf.common.stack (o := 128) (len := 56) (by decide) (by decide)
  have hW : ∀ q, InRange (reg s1.data .rdi) 4 q → InRange (sp - 120#64) 48 q := fun q hq ↦ by
    rw [hrdi] at hq; exact in_sub hq (by omega) (by decide)
  have hstkW : ∀ q, InRange (reg s1.data .rdi) 4 q → StkOf L i q := fun q hq ↦ hstk q (hlz.1 q (hW q hq))
  have hnwW : NoWrap (reg s1.data .rdi) 4 := by
    have := hlz.2.2
    rw [hrdi]; unfold NoWrap; rcases hoff with rfl | rfl <;> bv_omega
  have hgotW : GotApart (reg s1.data .rdi) 4 := gotApart_sub hgot fun q hq ↦ hlz.1 q (hW q hq)
  have hmapW : ∀ s2, CallEnd kl j (sp - 128#64) 56 8 (Kraken.label! "pthread_key_create") s1 s2 →
      Mapped s2.data.dmem (reg s1.data .rdi) 4 := fun s2 hce x hx ↦ by
    have hin : InRange (sp - 128#64) 56 (reg s1.data .rdi + BitVec.ofNat 64 x) := by
      have := hfb.2.2
      rw [hrdi]; unfold InRange; rcases hoff with rfl | rfl <;> bv_omega
    obtain ⟨he, hlt⟩ := eq_add_of_inRange hin
    rw [he]; exact hce.2.2.2.2.2.2.2 _ hlt
  have hncs : SiteOk L i rt (sp - 128#64) 56 8 s1 → ∀ q, InRange (reg s1.data .rdi) 4 q →
      ¬ callStk s1.data rt.budget q := fun hsite q hq ↦
    not_callStk hsite.budget (by rw [hu.rsp]; exact hlz.2.2) (by rw [hu.rsp]; exact hW q hq)
  rcases lz_call hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hnr hown hpl hw hcl hj hls hl hL.create_ne_free
      hu hf hp1 hm1M hc1 (Wn := InRange (reg s1.data .rdi) 4)
      (fun q hq ↦ by
        rw [hrdi] at hq
        exact in_sub2 (o := 12) hq (by omega) (by omega) (by decide))
      (Qp := LibRetQ L i s1.data (fun g ↦ (Lg g ∧ True) ∧ True) (createPost Call B K))
      (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (Lw := fun _ ↦ True)
      (fun s2 hce hsite ↦ create_step hL hy hFW hstko hce hstkW (hmapW s2 hce) hnwW hgotW (hncs hsite) hsite)
      (fun _ _ _ _ _ _ _ ↦ trivial)
      (Q := fun g g' st' ↦ LiveKept B K (fun _ ↦ False) g g' ∧ ((reg st'.data .rax).setWidth 32 = 0 →
        ∃ n, WordAt st'.data.dmem (reg s1.data .rdi) 4 n ∧ K g' n ∧ ¬ K g n))
      (fun s2 hce hsite ↦ create_post hL hy hstko hce hsite hstkW (hmapW s2 hce) hnwW hgotW (hncs hsite)) with
    hrun | ⟨m3, u, hm3, hm3M, hlat, hf3, hp3, hmem3, hc3, hd3, hfr3, hsv3, hKK3, hst3, hown3, hdk3, hn3, hIS3, l,
      ⟨hkeep, hnew⟩, hvl, hml⟩
  · exact .inl hrun
  refine .inr ⟨m3, u, hm3, hm3M, hlat, hf3, hp3, hmem3, hc3, hd3, hfr3, hsv3,
    fun v ↦ (hKK3 v).snoc fun _ hk ↦ hkeep.2 v hk id, hn3, hIS3, fun h0 ↦ ?_,
    fun k h1 h2 ↦ hst3 k h1 (by omega), hown3.snoc fun _ ↦ ownStep_of_kept hdk3 hkeep fun _ h ↦ h.elim⟩
  have hrax : reg u.data .rax = reg l.data .rax := (congrArg (fun s : MachineState ↦ reg s.data .rax) hvl).symm
  obtain ⟨key, hwk, hk1, hk0⟩ := hnew (hrax ▸ h0)
  refine ⟨key, ?_, hk1, hk0⟩
  rw [← hrdi]
  exact wa_tr hwk (by decide) fun q hq ↦ hml q (hstko _ q (hstkW q hq))

include hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko in
/-- **`pthread_key_delete` at `lazy_init`'s `j`** (22 or 33, the key EDI at the site), by `lz_call` with
`delete_step` and `delete_post`: the key was made live by thread `i`'s step at `c` and kept live by its steps since
(`KeysKept`), so it is live where the call starts (`made_live`). The start runs at `M`, or at `m3 + 1` it stands on
its view at `j + 1`, as `lz_call` leaves it, every live key but the deleted one kept up to `m3 + 1`; `OwnOn` up to
`m3 + 1` (the deleted key one the thread made and held, `MadeHeld`), the thread at states of `Inv`. -/
theorem lz_delete {kl j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl) {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code ProverX64V3Clmul.Runtime.LazyKeyLazyInit.jumpTargets
      [j + 1] j (cGot "pthread_key_delete" 56 8) = some [⟨[], S', .call "pthread_key_delete" (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ [j + 1]) (hkh : KeysHeld r i K n M)
    {s1 : MachineState} {m1 : Nat} (hu : LAt kl (sp - 120#64) j s1)
    (hf : LzFacts L i rt sp box tp dp p wp np nl num s1.data)
    (hp1 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M)
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (2 + o m1))
    {c : Nat} (hnc : n ≤ c) (hcm : c < m1) (hISc : Lift.IS r i c) (hnot : ¬ K (r.s c).lib (keyOf s1.data))
    (hmade : K (r.s (c + 1)).lib (keyOf s1.data)) (hKK : KeysKept r i K (c + 1) m1 (keyOf s1.data)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 u, m1 ≤ m3 ∧ m3 < M ∧ LAt kl (sp - 120#64) (j + 1) u ∧
        LzFacts L i rt sp box tp dp p wp np nl num u.data ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u (m3 + 1) ∧
        u.data.dmem = (r.s (m3 + 1)).view (arch lib Call Spawn) i ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ q, InRange (sp - 120#64 + BitVec.ofNat 64 24) 24 q → u.data.dmem.get? q = s1.data.dmem.get? q) ∧
        (∀ g, calleeSaved g = true → reg u.data g = reg s1.data g) ∧
        (∀ v, v ≠ keyOf s1.data → KeysKept r i K m1 (m3 + 1) v) ∧
        (∀ k, m1 ≤ k → k < m3 + 1 → StandsAt r i Inv k) ∧ OwnOn r i K B box n m1 (m3 + 1) := by
  have hls : "pthread_key_delete" ∈ threadSyms ++ startRtSyms := by simp [threadSyms]
  have hlm : "pthread_key_delete" ∈ startLabels := by simp [startLabels]
  have hl : lib (Kraken.label! "pthread_key_delete") := hL.startLib _ ⟨_, hlm, rfl⟩
  rcases lz_call hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hnr hown hpl hw hcl hj hls hl
      hL.delete_ne.2.2.2.2 hu hf hp1 hm1M hc1 (Wn := fun _ ↦ False) (fun _ h ↦ h.elim)
      (Qp := LibRetQ L i s1.data (fun g ↦ (Lg g ∧ True) ∧ K g (keyOf s1.data)) (deletePost Call B K))
      (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (Lw := fun g ↦ K g (keyOf s1.data))
      (fun s2 hce hsite ↦ delete_step hL hy hFW hstko hce hsite)
      (fun m2 hm2 hKKm k' hk1 hk2 hno ↦ made_live hkh hnc hISc hnot hmade hk2
        ((hKK.trans (hKKm _)).trans (KeysKept.of_wait hno)) k' (by omega) (Nat.le_refl _))
      (Q := fun g g' _ ↦ LiveKept B K (· = keyOf s1.data) g g')
      (fun s2 hce hsite ↦ delete_post hL hy hstko hce hsite) with
    hrun | ⟨m3, u, hm3, hm3M, hlat, hf3, hp3, hmem3, hc3, hd3, hfr3, hsv3, hKK3, hst3, hown3, hdk3, -, -, l, hkeep,
      -, -⟩
  · exact .inl hrun
  exact .inr ⟨m3, u, hm3, hm3M, hlat, hf3, hp3, hmem3, hc3, hd3, hfr3, hsv3,
    fun v hv ↦ (hKK3 v).snoc fun _ hk ↦ hkeep.2 v hk hv, fun k h1 h2 ↦ hst3 k h1 (by omega),
    hown3.snoc fun _ ↦ ownStep_of_kept hdk3 hkeep fun v hv hk ↦ by
      subst hv
      exact ⟨c, hnc, by omega, hISc, hnot, made_live hkh hnc hISc hnot hmade (by omega)
        (hKK.trans (hKK3 _)) ⟩⟩

include hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hown in
/-- **`lazy_init`'s install of its key in `DTORS`** (30, the `lock cmpxchgq` by `cas_upto` with `cas_stepA`; RAX
`0`, RDI the thread's key, not `0`): the start runs at `M`, or at `m' + 1` it stands on its view at 31, with
`LzFacts`, the count carried, `DTORS` set, the frame's bytes as at the `lock cmpxchgq`, the library's state kept by
the thread's one step, so the box still a live block (`StageLib` from `m`, the others keeping it and `DTORS`' key
over the wait). Either the key is installed (ZF set, the registers kept), or another thread's key was there first
(ZF clear, RAX that key, the other registers kept), and `DTORS` still holds it, `DtorsKey` at `m' + 1`. -/
theorem lz_cas (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) {kl : Nat}
    (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl) {s : MachineState} {m : Nat}
    (hu : LAt kl (sp - 120#64) 30 s) (hf : LzFacts L i rt sp box tp dp p wp np nl num s.data)
    (hrax : reg s.data .rax = 0#64) (hrdi : reg s.data .rdi ≠ 0#64)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) (hL0 : StageLib r i n K B box 7 m) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' u, m ≤ m' ∧ m' < M ∧ LAt kl (sp - 120#64) 31 u ∧ LzFacts L i rt sp box tp dp p wp np nl num u.data ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u (m' + 1) ∧
        WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m' + 1)) ∧
        ¬ WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 ∧
        (∀ q, InRange (sp - 120#64 + BitVec.ofNat 64 24) 24 q → u.data.dmem.get? q = s.data.dmem.get? q) ∧
        (∀ v, KeysKept r i K m (m' + 1) v) ∧ StageLib r i n K B box 8 (m' + 1) ∧
        ((u.data.status.zf = true ∧ ∀ g, reg u.data g = reg s.data g) ∨
          (u.data.status.zf = false ∧ (∀ g, g ≠ .rax → reg u.data g = reg s.data g) ∧
            DtorsKey r i K n (m' + 1) ∧ ∃ w, w ≠ 0 ∧
              WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 w ∧
              ((reg u.data .rax).setWidth 32).toNat = w % 2 ^ 32)) := by
  have hnD : (addrOf dtorsKeyLabel).toNat + 8 ≤ 2 ^ 64 := by have := (addrOf dtorsKeyLabel).isLt; omega
  have hlz := stkFrame hf.common.stack (o := 120) (len := 48) (by decide) (by decide)
  have hLz : LzPc s.pc := ⟨kl, 30, hpl, by decide, hu.pc⟩
  have hl : ¬ lib s.pc := not_lib_lz hlib hLz
  have hA := cas_stepA (Spawn := Spawn) (tb := (L.tb i)) (F := F) (Wa := fun _ ↦ False) hpl hy
    (fun q hF hd ↦ hFW q (.inr (.inr (.inr (.inr (.inr (.inr (.inl hd))))))) hF) hu.pc hl hf.common.dtors hal
  have hs : StepP lib Call Spawn (L.tb i) F (fun _ ↦ False) (StartRd L i box tp dp p wp np nl num) R Lg
      (StartPlace lib) Inv s _ :=
    StepP.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
      (fun _ h ↦ h) ⟨hA, .inr (.inl (LzPc.code hLz)), hI.lazy s hLz⟩
  have hR0 : R s.data.dmem ((r.s m).view (arch lib Call Spawn) i) := hp.rel
  rcases cas_upto hsys hsp r i n hlib hy hG hpl hs hu.pc hnD
      (fun d hd j hj ↦ hy.mapped _ _ hd _ (.inl (inRange_ofNat hj (by decide))) (hf.common.dtors j hj)) hp hmM
      Lift.noReadOn_none with
    hrun | ⟨m', s', hm', hm'M, ⟨-, hmid⟩, hp', hstw, hno, hwait, hIS, hlibeq, hpc', hdf', hso, hcase⟩
  · exact .inl hrun
  have hnm : n ≤ m := hp.1.1.1
  -- over the wait the others keep `DTORS`' key and the box; the thread's step keeps the library's state
  have hLw := StageLib.span (j' := 7) hIB hdo hbo (Nat.le_refl _) hnm hm' (by omega)
    (hp'.1.1.2.1.mono (Nat.le_succ _)) (OwnOn.of_wait hno) (fun k h1 h2 ↦ hstw k h1 (by omega)) hL0
  have hL1 : StageLib r i n K B box 8 (m' + 1) :=
    ⟨fun h ↦ absurd h (by decide), fun _ ↦ by rw [hlibeq]; exact hLw.2 (by decide)⟩
  have hR' : R s'.data.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i) := hp'.rel
  have hRm : R s.data.dmem ((r.s m').view (arch lib Call Spawn) i) := hy.trans _ _ _ hR0 hwait
  -- the kept bytes off `DTORS`, on the view after, as at the `lock cmpxchgq`
  have hkeep : ∀ q, StartKeptB L i box tp dp p wp np nl num q → ¬ InRange (addrOf dtorsKeyLabel) 8 q →
      ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q = s.data.dmem.get? q := fun q hq hd ↦
    (hy.keep _ _ hR' q hq).trans (hmid q hq hd)
  have hstkK : ∀ q, StackReg rt sp q → StartKeptB L i box tp dp p wp np nl num q ∧
      ¬ InRange (addrOf dtorsKeyLabel) 8 q := fun q hq ↦ ⟨.inl (hstk q hq), fun hd ↦ hap q (off_dtors hd) hq⟩
  have hmap : Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
      (startDepth rt + 8) := fun j hj ↦ by
    have hq := inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj
      (by have := hf.common.stack.noWrap; unfold NoWrap at this; omega)
    rw [hkeep _ (hstkK _ hq).1 (hstkK _ hq).2]
    exact hf.common.stack.mapped j hj
  have hcnt' : Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i) tp 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := tp) hj (by decide)
    rw [hso _ fun hd ↦ (dtors_apart hwa).2.2 _ hd (in_wide hq (by decide))]
    exact hy.mapped _ _ hRm _ (.inr hq) (hf.common.handle.cnt j hj)
  have hDm : Mapped ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 := fun j hj ↦
    hy.mapped _ _ hRm _ (.inl (inRange_ofNat hj (by decide))) (hf.common.dtors j hj)
  -- the count: the others' moves over the wait, then the thread's step writes `DTORS` alone
  have hc' : WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m' + 1)) := by
    have h := count_keep r i n hcnt (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hown hnm 2 hc (m' - m) (by omega)
      (hp'.1.1.2.1.mono (by omega)) fun j h1 h2 hj ↦ absurd hj (hno j h1 (by omega))
    rw [show m + (m' - m) = m' by omega] at h
    rw [((hcnt m' (by omega) (by omega) (hp'.1.1.2.1.mono (by omega))).2.1 hIS)]
    exact DrainWalk.wordAt_tr h fun x hx ↦ hso _ fun hd ↦
      (dtors_apart hwa).2.2 _ hd (in_wide (inRange_ofNat hx (by decide)) (by decide))
  -- the state on the view
  have hp'v := SPos.toView hy.refl hp'
  have hKK : ∀ v, KeysKept r i K m (m' + 1) v := fun _ ↦ KeysKept.of_lib fun k h1 h2 hISk ↦ by
    rcases Nat.lt_or_ge k m' with hk | hk
    · exact absurd hISk (hno k h1 hk)
    · obtain rfl : k = m' := by omega
      exact hlibeq
  have hfr : ∀ q, InRange (sp - 120#64 + BitVec.ofNat 64 24) 24 q →
      ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q = s.data.dmem.get? q := fun q hq ↦
    let hq' := hlz.1 q (in_sub (o := 24) hq (by decide) (by decide))
    hkeep q (hstkK q hq').1 (hstkK q hq').2
  have hlzm : Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i) (sp - 120#64) 48 :=
    (stkFrame (d := (r.s (m' + 1)).view (arch lib Call Spawn) i)
      ⟨hmap, hf.common.stack.noWrap, hf.common.stack.align⟩ (o := 120) (len := 48) (by decide) (by decide)).2.1
  have hpc31 : s'.pc = Host.addrOf (kl + 31) := hpc'
  rcases hcase with ⟨-, hzf, hregs, hw⟩ | ⟨hne, hzf, heqv, hrax', hregs⟩
  · -- installed
    have hv0 : (reg s.data .rdi).toNat ≠ 0 := fun h ↦ hrdi (BitVec.eq_of_toNat_eq (by simpa using h))
    refine .inr ⟨m', view s' ((r.s (m' + 1)).view (arch lib Call Spawn) i), hm', hm'M,
      ⟨hpc31, (hregs .rsp).trans hu.rsp, (hregs .rbp).trans hu.rbp, hlzm⟩,
      hf.tr htls hwa (fun q hq hx ↦ hkeep q hq.1 fun hd ↦ hx (.inr hd)) hmap hcnt' hw.1 (hregs .r14) (hregs .r15)
        hdf', hp'v, hc', fun h0 ↦ hv0 (hw.2.symm.trans h0.2), hfr, hKK, hL1, .inl ⟨hzf, hregs⟩⟩
  · -- another thread's key first
    have hne0 : wordOf ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ≠ 0 := by
      rw [hrax] at hne; simpa using hne
    refine .inr ⟨m', view s' ((r.s (m' + 1)).view (arch lib Call Spawn) i), hm', hm'M,
      ⟨hpc31, (hregs .rsp (by decide)).trans hu.rsp, (hregs .rbp (by decide)).trans hu.rbp, hlzm⟩,
      hf.tr htls hwa (fun q hq hx ↦ hkeep q hq.1 fun hd ↦ hx (.inr hd)) hmap hcnt' (by rw [heqv]; exact hDm)
        (hregs .r14 (by decide)) (hregs .r15 (by decide)) hdf', hp'v, hc',
      fun h0 ↦ hne0 (by rw [← heqv]; exact h0.2), hfr, hKK, hL1,
      .inr ⟨hzf, hregs, (hLw.1 (by decide)).own (B := B) (box := box) hIS ⟨fun k h1 h2 _ q _ ↦ by
          obtain rfl : k = m' := by omega
          rw [heqv], fun v hv _ ↦ by rw [hlibeq]; exact hv, fun hb ↦ by rw [hlibeq]; exact hb⟩,
        _, hne0, by rw [heqv]; exact ⟨hDm, rfl⟩, ?_⟩⟩
    show ((reg s'.data .rax).setWidth 32).toNat = _
    rw [hrax', BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]

include hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hown in
/-- **`lazy_init`'s return** (42, `LRet`, the words its prologue saved and the return address `w` in its frame): the
start runs at `M`, or at `m'` it stands back in `thread_start` at 91 (`TAt`, placed at `k`, the return address
`k + 91`), RBX the saved one (`box`), RAX as at 42, with `LzFacts`, the count carried, `DTORS` still set if it was,
every live key kept, `OwnOn`, the thread at states of `Inv`. -/
theorem lz_ret {kl k : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl) {w : Nat}
    (hw : Int64.ofBitVec (BitVec.ofNat 64 w) = Host.addrOf (k + 91)) {u0 : MachineData} {s : MachineState}
    {m : Nat} (hu : LRet kl (sp - 120#64) u0 s) (hf : LzFacts L i rt sp box tp dp p wp np nl num s.data)
    (hfr0 : LzFrame (sp - 120#64) box (sp - 8#64) w u0.dmem) (hfr : LzFrame (sp - 120#64) box (sp - 8#64) w s.data.dmem)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' u, m ≤ m' ∧ m' ≤ M ∧ ThreadStart.TAt k (sp - 80#64) 91 u ∧
        LzFacts L i rt sp box tp dp p wp np nl num u.data ∧ reg u.data .rbx = box ∧
        reg u.data .rax = reg s.data .rax ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (2 + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ v, KeysKept r i K m m' v) ∧ (∀ k, m ≤ k → k < m' → StandsAt r i Inv k) ∧
        OwnOn r i K B box n m m' := by
  have hlz := stkFrame hf.common.stack (o := 120) (len := 48) (by decide) (by decide)
  rcases lz_walk hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.lret_run hpl hlz.2.2 hu.pc hu.rsp hu.mapped) hp hmM hc with
    hrun | ⟨m', u, hm, hm', ⟨hpc, hrsp, hregs, hdf, hmf⟩, hso, hp', hc', hd', hKK, hst, hown'⟩
  · exact .inl hrun
  have hf' := hf.frame htls hwa hap hlz.1 hso hmf (hregs .r14 (by decide)) (hregs .r15 (by decide)) hdf
  have hsv : ∀ {x : BitVec 64} {o' : Nat}, WordAt u0.dmem (sp - 120#64 + BitVec.ofNat 64 o') 8 x.toNat →
      BitVec.ofNat 64 (wordOf u0.dmem (sp - 120#64 + BitVec.ofNat 64 o') 8) = x := fun h ↦ by
    rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine .inr ⟨m', u, hm, hm', ⟨?_, ?_, ?_, (tFrame hf'.common.stack).2.1⟩, hf',
    (hregs .rbx (by decide)).trans (hu.rbx.trans (hsv hfr0.1)), hregs .rax (by decide), hp', hc', hd', hKK, hst,
    hown'⟩
  · rw [hpc, hfr.2.2.2, hw]
  · rw [hrsp]; bv_omega
  · rw [hregs .rbp (by decide), hu.rbp, hsv hfr0.2.1]; bv_omega

include hsys hsp hlib hy hFW hstk hap hG hI hcnt hown in
/-- **The calls that end the start in `lazy_init`** (47 and 55, the message on keys' printing, RSI the message; 60,
`key::unix::fail`): the start runs at `M`, or it ended, refused (`StartEnd.refused`, `Spawn.StartRefused`). -/
theorem lz_end {x0 : Nat} {kl j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl)
    (hj : j = 47 ∨ j = 55 ∨ j = 60) {u : MachineState} {m : Nat} (hu : LAt kl (sp - 120#64) j u)
    (hf : LzFacts L i rt sp box tp dp p wp np nl num u.data)
    (hrsi : j ≠ 60 → reg u.data .rsi = LazyInit.noKeysMsg ∨ reg u.data .rsi = LazyInit.zeroKeyMsg)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      EndBy r i n F sp (L.tb i) p wp tp x0 num m M := by
  have hfb := stkFrame hf.common.stack (o := 128) (len := 56) (by decide) (by decide)
  have he : sp - 120#64 - 8#64 = sp - BitVec.ofNat 64 128 := by bv_omega
  have hnw8 : (sp - 120#64 - 8#64).toNat + 56 ≤ 2 ^ 64 := by rw [he]; exact hfb.2.2
  have hm8 : Mapped u.data.dmem (sp - 120#64 - 8#64) 56 := by rw [he]; exact hfb.2.1
  have hfr : ∀ q, InRange (sp - 120#64 - 8#64) 56 q → StackReg rt sp q := fun q hq ↦ hfb.1 q (he ▸ hq)
  refine (lz_walk (K := fun _ _ ↦ True) (B := fun _ _ _ ↦ True) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hfr
    (LazyInit.lend_run hpl hnw8 hj hu hm8) hp hmM
    hc).imp_right fun ⟨m', u', hm, hm', ⟨h47, h60, hrsi'⟩, _, hp', _⟩ ↦
      endBy_of hp' hm hm' fun _ ↦ .refused ?_
  by_cases h6 : j = 60
  · exact .inl (h60 h6)
  · have h := hrsi h6
    rw [← hrsi'] at h
    exact .inr (.inl ⟨h47 h6, h⟩)

include hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko in
/-- **`lazy_init` from its `lock cmpxchgq`** (30, RAX `0`, RDI the key it made, not `0`: made live by thread `i`'s
step at `c` and kept live by its steps since), `thread_start` placed at `k` with the return address `k + 91` in the
frame: the start runs at `M`, or it ended refused (a failed `pthread_key_delete` of its own key, 60), or at `m'` it
stands back in `thread_start` at 91 with `LzFacts`, RBX the box, the count carried, `DTORS` set, the box a live
block (`StageLib`, carried from `m`), and the key in RAX (the installed one) `KeyOn`: its own key, made and held, or
another thread's, `DTORS`' key. -/
theorem lz_30 {x0 : Nat} (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M)
    (hkh : KeysHeld r i K n M) {kl k : Nat} (hpll : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl)
    {w : Nat} (hw : Int64.ofBitVec (BitVec.ofNat 64 w) = Host.addrOf (k + 91)) {u : MachineState} {m : Nat}
    (hu : LAt kl (sp - 120#64) 30 u) (hf : LzFacts L i rt sp box tp dp p wp np nl num u.data)
    (hfr : LzFrame (sp - 120#64) box (sp - 8#64) w u.data.dmem) (hrax : reg u.data .rax = 0#64)
    (hrdi : reg u.data .rdi ≠ 0#64) {c : Nat} (hnc : n ≤ c) (hcm : c < m) (hISc : Lift.IS r i c)
    (hnot : ¬ K (r.s c).lib (keyOf u.data)) (hmade : K (r.s (c + 1)).lib (keyOf u.data))
    (hKK : KeysKept r i K (c + 1) m (keyOf u.data))
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) (hL0 : StageLib r i n K B box 7 m) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      EndBy r i n F sp (L.tb i) p wp tp x0 num m M ∨
      ∃ m' u', m ≤ m' ∧ m' ≤ M ∧ ThreadStart.TAt k (sp - 80#64) 91 u' ∧
        LzFacts L i rt sp box tp dp p wp np nl num u'.data ∧ reg u'.data .rbx = box ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (2 + o m') ∧
        ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 ∧
        StageLib r i n K B box 8 m' ∧ KeyOn r i K n m' ((reg u'.data .rax).setWidth 32).toNat := by
  have hlz := stkFrame hf.common.stack (o := 120) (len := 48) (by decide) (by decide)
  rcases lz_cas hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hown hal hIB hdo hbo hpll hu hf hrax hrdi hp hmM
      hc hL0 with
    hrun | ⟨m1, u1, hm1, hm1M, hlat1, hf1, hp1, hc1, hd1, hfr1, hKK1, hL1, hcase⟩
  · exact .inl hrun
  have hF1 := hfr.tr hfr1
  -- 31: installed, to the return; or lost, to the delete of its own key
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.swap_run hpll hlz.2.2 hlat1) hp1 hm1M hc1 with
    hrun | ⟨m2, u2, hm2, hm2M, hQ2, hso2, hp2, hc2, hd2, hKK2, hst2, hown2⟩
  · exact .inl hrun
  have hL2 := StageLib.span hIB hdo hbo (Nat.le_refl 8) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hown2 hst2 hL1
  rcases hcase with ⟨hzf, hregs1⟩ | ⟨hzf, hregs1, hdk1, v, hv0, hwv1, hrax1⟩
  · rcases hQ2 with ⟨hret2, -, hrax2, hk2⟩ | ⟨-, hz, -⟩
    rotate_left
    · exact absurd (hzf.symm.trans hz) (by decide)
    have hf2 := hf1.frame htls hwa hap hlz.1 hso2 hret2.mapped hk2.1 hk2.2.1 hk2.2.2.1
    rcases lz_ret (K := K) (B := B) hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hown hpll hw hret2 hf2 hF1
        (hF1.tr hk2.2.2.2)
        hp2 hm2M hc2 with
      hrun | ⟨m3, u3, hm3, hm3M, hT3, hf3, hrbx3, hrax3, hp3, hc3, hd3, hKK3, hst3, hown3⟩
    · exact .inl hrun
    have hL3 := StageLib.span hIB hdo hbo (Nat.le_refl 8) hp2.1.1.1 hm3 hm3M hp3.1.1.2.1 hown3 hst3 hL2
    -- installed: its own key, made at `c` and held since
    have hkey : ((reg u3.data .rax).setWidth 32).toNat = keyOf u.data := by
      rw [hrax3, hrax2, hregs1 .rdi]; rfl
    refine .inr (.inr ⟨m3, u3, by omega, hm3M, hT3, hf3, hrbx3, hp3, hc3, hd3 (hd2 hd1), hL3, ?_⟩)
    rw [hkey]
    exact .inl ⟨c, hnc, by omega, hISc, hnot, made_live hkh hnc hISc hnot hmade hm3M
      (((hKK.trans (hKK1 _)).trans (hKK2 _)).trans (hKK3 _))⟩
  -- lost: delete its own key (33), then return with the installed one
  rcases hQ2 with ⟨-, hz, -⟩ | ⟨hlat2, -, hrbx2, hrdi2, hk2⟩
  · exact absurd (hz.symm.trans hzf) (by decide)
  have hf2 := hf1.frame htls hwa hap hlz.1 hso2 hlat2.mapped hk2.1 hk2.2.1 hk2.2.2.1
  have hF2 := hF1.tr hk2.2.2.2
  have hkey : keyOf u2.data = keyOf u.data := by unfold keyOf; rw [hrdi2, hregs1 .rdi (by decide)]
  rcases lz_delete hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hpll lzDel33
      callLeaf_sites.2.2.2.2.2.2.2.2.2.2.1 (by decide) hkh hlat2 hf2 hp2 hm2M hc2 hnc (by omega) hISc
      (by rw [hkey]; exact hnot) (by rw [hkey]; exact hmade)
      (by rw [hkey]; exact (hKK.trans (hKK1 _)).trans (hKK2 _)) with
    hrun | ⟨m3, u3, hm3, hm3M, hlat3, hf3, hp3, -, hc3, hd3, hfr3, hsv3, -, hst3, hown3⟩
  · exact .inl hrun
  have hL3 := StageLib.span hIB hdo hbo (Nat.le_refl 8) hp2.1.1.1 (by omega) (by omega) hp3.1.1.2.1 hown3 hst3 hL2
  have hF3 := hF2.tr hfr3
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.del2_run hpll hlz.2.2 hlat3) hp3 hm3M hc3 with
    hrun | ⟨m4, u4, hm4, hm4M, hQ4, hso4, hp4, hc4, hd4, -, hst4, hown4⟩
  · exact .inl hrun
  rcases hQ4 with ⟨hlat4, -, hk4⟩ | ⟨hret4, -, hrax4, hk4⟩
  · have hf4 := hf3.frame htls hwa hap hlz.1 hso4 hlat4.mapped hk4.1 hk4.2.1 hk4.2.2.1
    exact (lz_end (x0 := x0) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpll (.inr (.inr rfl)) hlat4 hf4
      (fun h ↦ absurd rfl h) hp4 hm4M hc4).imp_right fun h ↦ .inl (h.mono (by omega))
  have hL4 := StageLib.span hIB hdo hbo (Nat.le_refl 8) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hown4 hst4 hL3
  have hf4 := hf3.frame htls hwa hap hlz.1 hso4 hret4.mapped hk4.1 hk4.2.1 hk4.2.2.1
  rcases lz_ret (K := K) (B := B) hsys hsp hlib hy hFW hstk htls hap hwa hG hI hcnt hown hpll hw hret4 hf4 hF3
      (hF3.tr hk4.2.2.2)
      hp4 hm4M hc4 with
    hrun | ⟨m5, u5, hm5, hm5M, hT5, hf5, hrbx5, hrax5, hp5, hc5, hd5, -, hst5, hown5⟩
  · exact .inl hrun
  have hL5 := StageLib.span hIB hdo hbo (Nat.le_refl 8) hp4.1.1.1 hm5 hm5M hp5.1.1.2.1 hown5 hst5 hL4
  -- `DTORS` still holds the other thread's key, `DtorsKey` carried by the thread's steps and the others'
  obtain ⟨hdk5, hw5⟩ := dtorsKey_span hdo hp1.1.1.1 hm5M hp5.1.1.2.1
    (((hown2.trans hown3).trans hown4).trans hown5) hdk1 (m5 - (m1 + 1)) (by omega)
  rw [show m1 + 1 + (m5 - (m1 + 1)) = m5 by omega] at hdk5 hw5
  have hkey5 : ((reg u5.data .rax).setWidth 32).toNat = ((reg u1.data .rax).setWidth 32).toNat := by
    rw [hrax5, hrax4, hsv3 .rbx rfl, hrbx2]
  exact .inr (.inr ⟨m5, u5, by omega, hm5M, hT5, hf5, hrbx5, hp5, hc5, hd5 (hd4 (hd3 (hd2 hd1))), hL5,
    .inr ⟨v, hv0, hkey5.trans hrax1, hw5 v hv0 hwv1, hdk5⟩⟩)

include hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hgot in
/-- **`lazy_init`, from its entry** (`LEntry`, its frame at `sp - 120`, RBX the box, RBP `sp - 8`, the return address
`k + 91` at `sp - 80`): it makes a key (8), and where that key is `0` a second one (17) and deletes the first (22),
then installs its key (`lz_30`). The start runs at `M`, or it ended refused (out of keys, 47; two keys `0`, 55; a
failed delete, 60), or at `m'` it stands back in `thread_start` at 91 with `LzFacts`, RBX the box, the count
carried, `DTORS` set, the box a live block (`StageLib`, carried from `m` piece by piece), and the key in RAX
`KeyOn` (`lz_30`). -/
theorem lz_run {x0 : Nat} (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M)
    (hkh : KeysHeld r i K n M) {kl k : Nat} (hpll : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl)
    {w : Nat} (hw : Int64.ofBitVec (BitVec.ofNat 64 w) = Host.addrOf (k + 91)) {s : MachineState} {m : Nat}
    (hu : LEntry kl (sp - 120#64) s) (hf : LzFacts L i rt sp box tp dp p wp np nl num s.data)
    (hrbx : reg s.data .rbx = box) (hrbp : reg s.data .rbp = sp - 8#64)
    (hret : WordAt s.data.dmem (sp - 120#64 + BitVec.ofNat 64 40) 8 w)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M)
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m)) (hL0 : StageLib r i n K B box 7 m) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      EndBy r i n F sp (L.tb i) p wp tp x0 num m M ∨
      ∃ m' u', m ≤ m' ∧ m' ≤ M ∧ ThreadStart.TAt k (sp - 80#64) 91 u' ∧
        LzFacts L i rt sp box tp dp p wp np nl num u'.data ∧ reg u'.data .rbx = box ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R u' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (2 + o m') ∧
        ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 ∧
        StageLib r i n K B box 8 m' ∧ KeyOn r i K n m' ((reg u'.data .rax).setWidth 32).toNat := by
  have hlz := stkFrame hf.common.stack (o := 120) (len := 48) (by decide) (by decide)
  -- 0 → 5: the prologue
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.lhead_saved hpll hlz.2.2 hu) hp hmM hc with
    hrun | ⟨m1, u1, hm1, hm1M, ⟨hlat1, hsv1, hw24, hw32, hb40, hdf1⟩, hso1, hp1, hc1, -, hKK1, hst1, hown1⟩
  · exact .inl hrun
  have hL1 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hown1 hst1 hL0
  have hf1 := hf.frame htls hwa hap hlz.1 hso1 hlat1.mapped hsv1.2.2.2.1 hsv1.2.2.2.2 hdf1
  have hF1 : LzFrame (sp - 120#64) box (sp - 8#64) w u1.data.dmem :=
    ⟨by rw [← hrbx]; exact hw24, by rw [← hrbp]; exact hw32, wa_tr hret (by decide) hb40⟩
  -- 5: the destructor's load
  rcases lz_fn (K := K) (B := B) hsys hsp hlib hy hG hI hcnt hown hal hpll (.inl rfl) hlat1.pc hf1.common.dtorsFn hp1
      hm1M hc1 with
    hrun | ⟨m2, u2, hm2, hm2M, hpc2, hrg2, hdf2, hmem2, hp2, hc2, -, hKK2, hst2, hown2⟩
  · exact .inl hrun
  have hL2 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hown2 hst2 hL1
  have hlat2 : LAt kl (sp - 120#64) 6 u2 := ⟨hpc2, (hrg2 .rsp (by decide)).trans hlat1.rsp,
    (hrg2 .rbp (by decide)).trans hlat1.rbp, mp_tr hlat1.mapped (by decide) fun q _ ↦ hmem2 q⟩
  have hf2 := hf1.same htls hwa hmem2 (hrg2 .r14 (by decide)) (hrg2 .r15 (by decide)) hdf2
  have hF2 := hF1.tr fun q _ ↦ hmem2 q
  -- 6 → 8, and the first key
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.make_run hpll hlz.2.2 hlat2) hp2 hm2M hc2 with
    hrun | ⟨m3, u3, hm3, hm3M, ⟨hlat3, -, hrdi3, hk3⟩, hso3, hp3, hc3, -, hKK3, hst3, hown3⟩
  · exact .inl hrun
  have hL3 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp2.1.1.1 hm3 hm3M hp3.1.1.2.1 hown3 hst3 hL2
  have hf3 := hf2.frame htls hwa hap hlz.1 hso3 hlat3.mapped hk3.1 hk3.2.1 hk3.2.2.1
  have hF3 := hF2.tr hk3.2.2.2
  rcases lz_create hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hgot hpll lzMake8
      callLeaf_sites.2.2.2.2.2.2.2.1 (by decide) (.inr rfl) hlat3 hrdi3 hf3 hp3 hm3M hc3 with
    hrun | ⟨m4, u4, hm4, hm4M, hlat4, hf4, hp4, -, hc4, -, hfr4, -, hKK4, hn4, hIS4, hsucc4, hst4, hown4⟩
  · exact .inl hrun
  have hL4 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp3.1.1.1 (by omega) (by omega) hp4.1.1.2.1 hown4 hst4 hL3
  have hF4 := hF3.tr hfr4
  -- 9: out of keys, the key, or a key `0`
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.made_run hpll hlz.2.2 hlat4) hp4 hm4M hc4 with
    hrun | ⟨m5, u5, hm5, hm5M, hQ5, hso5, hp5, hc5, -, hKK5, hst5, hown5⟩
  · exact .inl hrun
  have hL5 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp4.1.1.1 hm5 hm5M hp5.1.1.2.1 hown5 hst5 hL4
  rcases hQ5 with ⟨hlat5, -, hrsi5, hk5⟩ | ⟨hlat5, hok5, hne5, hrax5, hrdi5, -, hk5⟩ | ⟨hlat5, hok5, hz5, hk5⟩
  · have hf5 := hf4.frame htls hwa hap hlz.1 hso5 hlat5.mapped hk5.1 hk5.2.1 hk5.2.2.1
    exact (lz_end (x0 := x0) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpll (.inl rfl) hlat5 hf5
      (fun _ ↦ .inl hrsi5) hp5 hm5M hc5).imp_right fun h ↦ .inl (h.mono (by omega))
  · -- the key: install it
    have hf5 := hf4.frame htls hwa hap hlz.1 hso5 hlat5.mapped hk5.1 hk5.2.1 hk5.2.2.1
    obtain ⟨key, hwk, hk1, hk0⟩ := hsucc4 hok5
    obtain ⟨hka, hklt⟩ := keyAt_eq hwk
    have hkey : keyOf u5.data = key := by unfold keyOf; rw [hrdi5, hka]; exact low32_ofNat hklt
    have hrdi0 : reg u5.data .rdi ≠ 0#64 := fun h ↦ hne5 (by rw [← hrdi5, h]; rfl)
    rcases lz_30 (x0 := x0) hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hal hIB hdo hbo hkh
        hpll hw hlat5 hf5 (hF4.tr hk5.2.2.2) hrax5 hrdi0 hn4 (by omega) hIS4 (by rw [hkey]; exact hk0)
        (by rw [hkey]; exact hk1) (by rw [hkey]; exact hKK5 key) hp5 hm5M hc5 hL5 with
      h | h | ⟨m', u', h1, rest⟩
    · exact .inl h
    · exact .inr (.inl (h.mono (by omega)))
    · exact .inr (.inr ⟨m', u', by omega, rest⟩)
  -- a key `0`: a second key (17), and delete the first (22)
  have hf5 := hf4.frame htls hwa hap hlz.1 hso5 hlat5.mapped hk5.1 hk5.2.1 hk5.2.2.1
  have hF5 := hF4.tr hk5.2.2.2
  obtain ⟨key, hwk, hk1, hk0⟩ := hsucc4 hok5
  obtain ⟨hka, hklt⟩ := keyAt_eq hwk
  have hkey0 : key = 0 := by rw [← low32_ofNat hklt, ← hka, hz5]; rfl
  rcases lz_fn (K := K) (B := B) hsys hsp hlib hy hG hI hcnt hown hal hpll (.inr rfl) hlat5.pc hf5.common.dtorsFn hp5
      hm5M hc5 with
    hrun | ⟨m6, u6, hm6, hm6M, hpc6, hrg6, hdf6, hmem6, hp6, hc6, -, hKK6, hst6, hown6⟩
  · exact .inl hrun
  have hL6 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp5.1.1.1 hm6 hm6M hp6.1.1.2.1 hown6 hst6 hL5
  have hlat6 : LAt kl (sp - 120#64) 15 u6 := ⟨hpc6, (hrg6 .rsp (by decide)).trans hlat5.rsp,
    (hrg6 .rbp (by decide)).trans hlat5.rbp, mp_tr hlat5.mapped (by decide) fun q _ ↦ hmem6 q⟩
  have hf6 := hf5.same htls hwa hmem6 (hrg6 .r14 (by decide)) (hrg6 .r15 (by decide)) hdf6
  have hF6 := hF5.tr fun q _ ↦ hmem6 q
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.make2_run hpll hlz.2.2 hlat6) hp6 hm6M hc6 with
    hrun | ⟨m7, u7, hm7, hm7M, ⟨hlat7, -, hrdi7, hk7⟩, hso7, hp7, hc7, -, hKK7, hst7, hown7⟩
  · exact .inl hrun
  have hL7 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp6.1.1.1 hm7 hm7M hp7.1.1.2.1 hown7 hst7 hL6
  have hf7 := hf6.frame htls hwa hap hlz.1 hso7 hlat7.mapped hk7.1 hk7.2.1 hk7.2.2.1
  have hF7 := hF6.tr hk7.2.2.2
  rcases lz_create hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hgot hpll lzMake17
      callLeaf_sites.2.2.2.2.2.2.2.2.1 (by decide) (.inl rfl) hlat7 hrdi7 hf7 hp7 hm7M hc7 with
    hrun | ⟨m8, u8, hm8, hm8M, hlat8, hf8, hp8, -, hc8, -, hfr8, -, hKK8, hn8, hIS8, hsucc8, hst8, hown8⟩
  · exact .inl hrun
  have hL8 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp7.1.1.1 (by omega) (by omega) hp8.1.1.2.1 hown8 hst8 hL7
  have hF8 := hF7.tr hfr8
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.made2_run hpll hlz.2.2 hlat8) hp8 hm8M hc8 with
    hrun | ⟨m9, u9, hm9, hm9M, hQ9, hso9, hp9, hc9, -, hKK9, hst9, hown9⟩
  · exact .inl hrun
  have hL9 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp8.1.1.1 hm9 hm9M hp9.1.1.2.1 hown9 hst9 hL8
  rcases hQ9 with ⟨hlat9, -, hrsi9, hk9⟩ | ⟨hlat9, hok9, hrdi9, hrbx9, hk9⟩
  · have hf9 := hf8.frame htls hwa hap hlz.1 hso9 hlat9.mapped hk9.1 hk9.2.1 hk9.2.2.1
    exact (lz_end (x0 := x0) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpll (.inl rfl) hlat9 hf9
      (fun _ ↦ .inl hrsi9) hp9 hm9M hc9).imp_right fun h ↦ .inl (h.mono (by omega))
  have hf9 := hf8.frame htls hwa hap hlz.1 hso9 hlat9.mapped hk9.1 hk9.2.1 hk9.2.2.1
  have hF9 := hF8.tr hk9.2.2.2
  have hkey9 : keyOf u9.data = 0 := by unfold keyOf; rw [hrdi9]; rfl
  rcases lz_delete hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hpll lzDel22
      callLeaf_sites.2.2.2.2.2.2.2.2.2.1 (by decide) hkh hlat9 hf9 hp9 hm9M hc9 hn4 (by omega) hIS4
      (by rw [hkey9, ← hkey0]; exact hk0) (by rw [hkey9, ← hkey0]; exact hk1)
      (by rw [hkey9]; exact (((hKK5 0).trans (hKK6 0)).trans ((hKK7 0).trans (hKK8 0))).trans (hKK9 0)) with
    hrun | ⟨m10, u10, hm10, hm10M, hlat10, hf10, hp10, -, hc10, -, hfr10, hsv10, hKK10, hst10, hown10⟩
  · exact .inl hrun
  have hL10 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp9.1.1.1 (by omega) (by omega) hp10.1.1.2.1 hown10 hst10
    hL9
  have hF10 := hF9.tr hfr10
  -- 23: a failed delete, a second key `0`, or install the second key
  rcases lz_walk (K := K) (B := B) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hlz.1
      (LazyInit.del_run hpll hlz.2.2 hlat10) hp10 hm10M hc10 with
    hrun | ⟨m11, u11, hm11, hm11M, hQ11, hso11, hp11, hc11, -, hKK11, hst11, hown11⟩
  · exact .inl hrun
  have hL11 := StageLib.span hIB hdo hbo (Nat.le_refl 7) hp10.1.1.1 hm11 hm11M hp11.1.1.2.1 hown11 hst11 hL10
  rcases hQ11 with ⟨hlat11, -, hk11⟩ | ⟨hlat11, -, -, hrsi11, hk11⟩ |
      ⟨hlat11, -, hne11, hrax11, hrdi11, hk11⟩
  · have hf11 := hf10.frame htls hwa hap hlz.1 hso11 hlat11.mapped hk11.1 hk11.2.1 hk11.2.2.1
    exact (lz_end (x0 := x0) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpll (.inr (.inr rfl)) hlat11 hf11
      (fun h ↦ absurd rfl h) hp11 hm11M hc11).imp_right fun h ↦ .inl (h.mono (by omega))
  · have hf11 := hf10.frame htls hwa hap hlz.1 hso11 hlat11.mapped hk11.1 hk11.2.1 hk11.2.2.1
    exact (lz_end (x0 := x0) hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpll (.inr (.inl rfl)) hlat11 hf11
      (fun _ ↦ .inr hrsi11) hp11 hm11M hc11).imp_right fun h ↦ .inl (h.mono (by omega))
  have hf11 := hf10.frame htls hwa hap hlz.1 hso11 hlat11.mapped hk11.1 hk11.2.1 hk11.2.2.1
  obtain ⟨key2, hwk2, hk21, hk20⟩ := hsucc8 hok9
  obtain ⟨hka2, hklt2⟩ := keyAt_eq hwk2
  have hrbx10 : reg u10.data .rbx = BitVec.ofNat 64 key2 := by rw [hsv10 .rbx rfl, hrbx9, hka2]
  have hkey11 : keyOf u11.data = key2 := by
    unfold keyOf; rw [hrdi11, low32_ext, hrbx10]; exact low32_ofNat hklt2
  have hk2ne : key2 ≠ 0 := fun h0 ↦ hne11 (by rw [hrbx10, h0]; rfl)
  have hrdi0 : reg u11.data .rdi ≠ 0#64 := fun h ↦ hk2ne (by rw [← hkey11]; unfold keyOf; rw [h]; rfl)
  rcases lz_30 (x0 := x0) hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hal hIB hdo hbo hkh
      hpll hw hlat11 hf11 (hF10.tr hk11.2.2.2) hrax11 hrdi0 hn8 (by omega) hIS8 (by rw [hkey11]; exact hk20)
      (by rw [hkey11]; exact hk21)
      (by rw [hkey11]; exact ((hKK9 key2).trans (hKK10 key2 (by rw [hkey9]; exact hk2ne))).trans (hKK11 key2))
      hp11 hm11M hc11 hL11 with
    h | h | ⟨m', u', h1, rest⟩
  · exact .inl h
  · exact .inr (.inl (h.mono (by omega)))
  · exact .inr (.inr ⟨m', u', by omega, rest⟩)

end

end ProverAsm.Threads.Start
