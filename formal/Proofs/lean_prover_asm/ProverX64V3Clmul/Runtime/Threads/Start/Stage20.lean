import ProverX64V3Clmul.Runtime.Threads.Start.Stage18
import ProverX64V3Clmul.Runtime.Threads.Start.HkCallees

/-!
# The start's twenty-first stage: the spawn hooks, from `register` back to the shim (threads, a thread's start)

`adv_atHk92`: back from `register` in the spawn hooks (92, `StartAt.atHk92`, stage `20`), the hooks' frame the 112
bytes at `sp - 360`: `SPAWN_HOOKS`' state byte set to `0` (92, `tls92_run`), the walk to its word (`hkReg_run`), the
old hooks read (19, `tls19_run`: `0`, a new thread's) and stored in the frame (`hkTake_run`), the closure's hooks
(`0`) stored in `SPAWN_HOOKS` (21, `tls21_run`), the call of `SpawnHooks::drop` on the old hooks (`hkSet_run`, the
call at 23, `sd_run`: it stores the `0` it read and returns), the vector of hooks read (`hkDropped_run`, 32 to 34:
the copy's capacity and length `0`), its `drop_glue` (`hkVec0_run`, the call at 72, `drop0_run`: an empty slice), the
epilogue (`hkEnd0_run`) and the return (`hkRet_run`) to the shim's 24 (`StartAt.atSh24`, stage `21`). Or the start
runs at `M`. No call of the C library: every step is the thread's own, on its stack or its `SPAWN_HOOKS`.

The regions: the hooks' frame (`sp - 360`, 112 bytes); a call's frame and return address (`sp - 368`, 120 bytes);
`SpawnHooks::drop`'s frame with the hooks' (`sp - 424`, 176 bytes: its RDI is the hooks' word at `sp - 352`); and
`drop_glue`'s frame (`sp - 424`, 64 bytes). None meets the copy of the closure (`sp - 184`, 56 bytes); the return
address at `sp - 256` is the hooks' frame's word at 104, which the walks keep.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- `SPAWN_HOOKS`' 9 bytes are off every other thread-local word of the start. -/
theorem hooks_apart (hwa : StartWordsApart L i tb box tp dp p wp np nl num) {w : Label × Nat}
    (hw : w ∈ startTlsWords) (hne : (spawnHooksDtpoffLabel, 9) ≠ w) :
    ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange (blockOf tb (addrOf spawnHooksDtpoffLabel)) 9 q := by
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro q hq hc
  simp only [startTlsWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact hwa.std _ List.mem_cons_self _ hh0 (fun h ↦ absurd (congrArg Prod.snd h) (by decide)) q hq hc
  · exact hwa.std _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hh0
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide)) q hq hc
  · exact hne rfl
  · exact hwa.cells _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide)) q (in_wide hc (by decide)) hq
  · exact hwa.cells _ List.mem_cons_self _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide)) q (in_wide hc (by decide)) hq

omit [Host] in
/-- **The copy of the closure is off the frames below the shim's** (the `len` bytes at `sp - o`, ending at
`sp - 248` or below). -/
theorem copy_off {d : DataMem} {rt : Runtime} {sp : BitVec 64} (hs : StartStack d rt sp) {o len : Nat}
    (ho : o ≤ startFrames) (hl : len + 248 ≤ o) :
    ∀ q, InRange (sp - 248#64 + 64#64) 56 q → ¬ InRange (sp - BitVec.ofNat 64 o) len q := by
  intro q hq hf
  have hnw := hs.noWrap
  unfold NoWrap startDepth startFrames at hnw
  unfold startFrames at ho
  unfold InRange at hq hf
  bv_omega

omit [Host] in
/-- The bytes `0` of a word `0`, from another base. -/
theorem zero_bytes {d : DataMem} {a b : BitVec 64} {o : Nat} (h : WordAt d a 8 0)
    (hb : b + BitVec.ofNat 64 o = a) : ∀ j < 8, d.get? (b + BitVec.ofNat 64 (o + j)) = some 0 := fun j hj ↦ by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, WordAt.get? h hj]
  simp

omit [Host] in
/-- A return address's `loadInt` form is its word's, where it is mapped. -/
theorem ret_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d a 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofNat 64 (wordOf d a 8)) := by
  obtain ⟨j, hj, hv⟩ := LibcWitness.loadInt_word (d := d) (a := a) (v := BitVec.ofNat 64 (wordOf d a 8))
    ⟨hm, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 _ _)]⟩
  rw [hj, Option.getD_some, hv]

/-- **The facts of a stage from 40 on but the box and `SPAWN_HOOKS`, carried to `d'`** (`factsC_call` without
`HooksTls`): the kept bytes off the stack and the `errno` word as at `d`, the stack, the count and `DTORS`
mapped. -/
theorem factsD_call {rt : Runtime} {sp : BitVec 64}
    (htls : StartTlsIn L i (L.tls i).1) (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    {d d' : DataMem}
    (hoff : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q →
      d'.get? q = d.get? q)
    (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)) (hcnt : Mapped d' tp 8)
    (hD : Mapped d' (addrOf dtorsKeyLabel) 8)
    (common : StartCommon rt sp (L.tls i).1 tp p wp np nl d) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tls i).1 tp p wp np nl d' ∧ StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat := by
  have hX := factsOff_errno hwa
  have hXt := (errno_pairs hwa).1
  have hc0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have htm : ∀ w ∈ startTlsWords, Mapped d' (blockOf (L.tls i).1 (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  exact ⟨common_trX hX hoff common htm hmap hcnt hD, record_trX hX hoff record,
    wa_tr current (by decide) fun q hq ↦ hoff q (ko_tls (htls _ hc0 q hq)) (hXt _ hc0 q hq)⟩

/-- **After a walk on a frame of the start's stack region** (the `len` bytes at `b`), the facts of a stage from the
hooks on but the closure's copy (`factsD_call`). -/
theorem factsD_frame {rt : Runtime} {sp : BitVec 64} (htls : StartTlsIn L i (L.tls i).1)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {b : BitVec 64} {len : Nat}
    (hfr : ∀ q, InRange b len q → StackReg rt sp q) {d d' : DataMem}
    (hso : SameOutside d d' (InRange b len)) (hfm : Mapped d' b len)
    (common : StartCommon rt sp (L.tls i).1 tp p wp np nl d) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tls i).1 tp p wp np nl d' ∧ StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat := by
  have hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange b len (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hf
      rw [he]; exact hfm _ hlt
    · rw [hso _ hf]; exact common.stack.mapped j hj
  exact factsD_call htls hwa (fun q hq _ ↦ hso q fun hf ↦ hap q hq.2 (hfr q hf)) hmap
    (mp_tr common.handle.cnt (by decide) fun q hq ↦ hso q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf))
    (mp_tr common.dtors (by decide) fun q hq ↦ hso q fun hf ↦ hap q (off_dtors hq) (hfr q hf)) common record current

/-- **The facts the hooks carry**: the common facts, the worker's record, `CURRENT` and the copy of the closure. -/
def HkF (rt : Runtime) (sp tp p wp np : BitVec 64) (L : PoolLayout) (i nl num : Nat) (d : DataMem) : Prop :=
  StartCommon rt sp (L.tls i).1 tp p wp np nl d ∧ StartRecord d p wp num ∧
    WordAt d (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat ∧
    StartClosure d (sp - 248#64 + 64#64) p num

variable {rt : Runtime} {sp : BitVec 64}

/-- **After a walk on a frame below the shim's** (the `len` bytes at `b` in the start's stack region, apart from the
copy), the hooks' facts on `d'`. -/
theorem HkF.frame (htls : StartTlsIn L i (L.tls i).1)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {b : BitVec 64} {len : Nat}
    (hfr : ∀ q, InRange b len q → StackReg rt sp q)
    (hcp : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → ¬ InRange b len q) {d d' : DataMem}
    (hso : SameOutside d d' (InRange b len)) (hfm : Mapped d' b len) (h : HkF rt sp tp p wp np L i nl num d) :
    HkF rt sp tp p wp np L i nl num d' :=
  have ⟨c, r, cu⟩ := factsD_frame htls hwa hap hfr hso hfm h.1 h.2.1 h.2.2.1
  ⟨c, r, cu, closure_tr h.2.2.2 fun q hq ↦ hso q (hcp q hq)⟩

/-- **After steps that change no byte**, the hooks' facts on `d'`. -/
theorem HkF.same (htls : StartTlsIn L i (L.tls i).1)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {d d' : DataMem}
    (hmem : ∀ q, d'.get? q = d.get? q) (h : HkF rt sp tp p wp np L i nl num d) :
    HkF rt sp tp p wp np L i nl num d' :=
  have hfb := stkFrame h.1.stack (o := 360) (len := 112) (by decide) (by decide)
  h.frame htls hwa hap hfb.1 (copy_off h.1.stack (by decide) (by decide)) (fun q _ ↦ hmem q)
    (mp_tr hfb.2.1 (by decide) fun q _ ↦ hmem q)

/-- **After a store to `SPAWN_HOOKS`** (its 9 bytes in the thread's block, off the stack), the hooks' facts on
`d'`. -/
theorem HkF.cell (htls : StartTlsIn L i (L.tls i).1)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    {d d' : DataMem}
    (hso : SameOutside d d' (InRange (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 9))
    (hm : Mapped d' (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 9) (h : HkF rt sp tp p wp np L i nl num d) :
    HkF rt sp tp p wp np L i nl num d' := by
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hX := factsOff_tls hwa hh0
  have hxT : ∀ q, InRange (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 9 q →
      KO L i box tp dp p wp np nl num q := fun q hq ↦ ko_tls (htls _ hh0 q hq)
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q →
      ¬ InRange (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 9 q → d'.get? q = d.get? q :=
    fun q _ hx ↦ hso q hx
  have htm : ∀ w ∈ startTlsWords, Mapped d' (blockOf (L.tls i).1 (addrOf w.1)) w.2 := fun w hw ↦ by
    by_cases hwe : (spawnHooksDtpoffLabel, 9) = w
    · subst hwe; exact hm
    · exact mp_tr (h.1.tlsMap w hw).1 (by have := (h.1.tlsMap w hw).2; unfold NoWrap at this; omega)
        fun q hq ↦ hso q (hooks_apart hwa hw hwe q hq)
  have hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    have hnw := h.1.stack.noWrap
    unfold NoWrap at hnw
    have hq := LibcWitness.inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj (by omega)
    rw [hso _ fun hx ↦ hap _ (hxT _ hx).2 hq]
    exact h.1.stack.mapped j hj
  have hcnt : Mapped d' tp 8 := fun j hj ↦ by
    have hq := LibcWitness.inRange_ofNat (a := tp) hj (by decide)
    rw [hso _ fun hx ↦ hca _ hq (hxT _ hx).1]
    exact h.1.handle.cnt j hj
  have hD : Mapped d' (addrOf dtorsKeyLabel) 8 := mp_tr h.1.dtors (by decide) fun q hq ↦
    hso q fun hx ↦ hwa.tls_dtors _ hh0 q hx hq
  have hcs := stkFrame h.1.stack (o := 248) (len := 176) (by decide) (by decide)
  exact ⟨common_trX hX hoff h.1 htm hmap hcnt hD, record_trX hX hoff h.2.1,
    wa_tr h.2.2.1 (by decide) fun q hq ↦
      hso q (hooks_apart hwa List.mem_cons_self (fun e ↦ absurd (congrArg Prod.snd e) (by decide)) q hq),
    closure_tr h.2.2.2 fun q hq ↦ hso q fun hx ↦
      hap q (hxT q hx).2 (hcs.1 q (in_sub (o := 64) hq (by decide) (by decide)))⟩

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **The spawn hooks after `SpawnHooks::drop`, up to `M`**: from the hooks' 24 at a position at `m8` (the old hooks'
word at `sp - 352` `0`, RBX the copy), the vector's loads, its `drop_glue`, the epilogue and the return to the shim's
24 (stage `21`), or the start runs at `M`. -/
theorem hk_dropped (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (htls : StartTlsIn L i (L.tls i).1) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kg ks kh : Nat} (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    {s8 : MachineState} {m8 : Nat}
    (hp8 : SPos r i n (L.tls i).1 F (StartRd L i box tp dp p wp np nl num) R s8 m8) (hm8M : m8 ≤ M)
    (hc8 : WordAt ((r.s m8).view (arch lib Call Spawn) i) tp 8 (1 + o m8))
    (hd8 : ¬ WordAt ((r.s m8).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0)
    (hat8 : Hooks.HkAt kh (sp - 360#64) 24 s8) (f8 : HkF rt sp tp p wp np L i nl num s8.data.dmem)
    (ret8 : Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt s8.data.dmem (sp - 256#64) 8).getD 0)) =
      Host.addrOf (ks + 24))
    (hrbx8 : reg s8.data .rbx = sp - 248#64 + 64#64) (hdf8 : s8.data.df = false)
    (h0 : ∀ j < 8, s8.data.dmem.get? (sp - 360#64 + BitVec.ofNat 64 (8 + j)) = some 0) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ s' m', m8 ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tls i).1 F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        StartAt rt sp (L.tls i).1 box tp dp p wp np num nl (o m') 21 s' ((r.s m').view (arch lib Call Spawn) i) := by
  have hfb := stkFrame f8.1.stack (o := 360) (len := 112) (by decide) (by decide)
  obtain ⟨hfrT, -, hnwfT⟩ := stkFrame f8.1.stack (o := 368) (len := 120) (by decide) (by decide)
  obtain ⟨hfrG, -, hnwG⟩ := stkFrame f8.1.stack (o := 424) (len := 64) (by decide) (by decide)
  have hcopy : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → StackReg rt sp q := fun q hq ↦
    (stkFrame f8.1.stack (o := 248) (len := 176) (by decide) (by decide)).1 q
      (in_sub (o := 64) hq (by decide) (by decide))
  have cB := copy_off f8.1.stack (o := 360) (len := 112) (by decide) (by decide)
  have cT := copy_off f8.1.stack (o := 368) (len := 120) (by decide) (by decide)
  have cG := copy_off f8.1.stack (o := 424) (len := 64) (by decide) (by decide)
  have hretR : ∀ q, InRange (sp - 256#64) 8 q → InRange (sp - 360#64 + BitVec.ofNat 64 104) 8 q := fun q hq ↦ by
    unfold InRange at hq ⊢; bv_omega
  -- 24 → 32: the old hooks dropped
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkDropped_run hkh hfb.2.2 hat8 h0)) hp8 hm8M hc8 (hKi := KeptIn.a) with
    hrun | ⟨m9, s9, hm9, hm9M, ⟨⟨hat9, hsv9, -, hdf9, hrk9⟩, hso9⟩, hp9, hc9, hd9⟩
  · exact .inl hrun
  have f9 := f8.frame htls hwa hap hfb.1 cB hso9 hat9.mapped
  have ret9 := ret_tr ret8 fun q hq ↦ hrk9 q (hretR q hq)
  have hrbx9 : reg s9.data .rbx = sp - 248#64 + 64#64 := hsv9.1.trans hrbx8
  have hK32 : ∀ q, InRange (sp - 248#64 + 64#64) 32 q → StartKept L i box tp dp p wp np nl num q := fun q hq ↦
    .inl (hstk q (hcopy q (in_wide hq (by decide))))
  have hnw32 : NoWrap (sp - 248#64 + 64#64) 32 := by
    have := f9.2.2.2.dpNoWrap; unfold NoWrap at this ⊢; omega
  -- 32: the capacity, `0`
  rcases ro_upto hsys hsp hlib hy hG hcnt hown (a := sp - 248#64 + 64#64) (len := 32) hK32 (Ok₀ := CodePc)
      (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (Hooks.vec0_run hkh (.inl ⟨rfl, rfl⟩) hat9.pc hrbx9 (fun j hj ↦ f9.2.2.2.dpMapped j (by omega)) hnw32
        f9.2.2.2.cap f9.2.2.2.len) hp9 hm9M hc9 (hKi := KeptIn.a) with
    hrun | ⟨m10, s10, hm10, hm10M, ⟨hpc10, hr12_10, hrg10, hdf10, hmem10⟩, hp10, hc10, hd10⟩
  · exact .inl hrun
  have f10 := f9.same htls hwa hap hmem10
  -- 33: the buffer
  rcases ro_upto hsys hsp hlib hy hG hcnt hown (a := sp - 248#64 + 64#64) (len := 32) hK32 (Ok₀ := CodePc)
      (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (Hooks.data33_run hkh hpc10 ((hrg10 .rbx (by decide)).trans hrbx9)
        (fun j hj ↦ f10.2.2.2.dpMapped j (by omega)) hnw32 f10.2.2.2.cap f10.2.2.2.len) hp10 hm10M hc10
      (hKi := KeptIn.a) with
    hrun | ⟨m11, s11, hm11, hm11M, ⟨hpc11, -, hrg11, hdf11, hmem11⟩, hp11, hc11, hd11⟩
  · exact .inl hrun
  have f11 := f10.same htls hwa hap hmem11
  -- 34: the length, `0`
  rcases ro_upto hsys hsp hlib hy hG hcnt hown (a := sp - 248#64 + 64#64) (len := 32) hK32 (Ok₀ := CodePc)
      (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (Hooks.vec0_run hkh (.inr ⟨rfl, rfl⟩) hpc11
        ((hrg11 .rbx (by decide)).trans ((hrg10 .rbx (by decide)).trans hrbx9))
        (fun j hj ↦ f11.2.2.2.dpMapped j (by omega)) hnw32 f11.2.2.2.cap f11.2.2.2.len) hp11 hm11M hc11
      (hKi := KeptIn.a) with
    hrun | ⟨m12, s12, hm12, hm12M, ⟨hpc12, hrax12, hrg12, hdf12, hmem12⟩, hp12, hc12, hd12⟩
  · exact .inl hrun
  have f12 := f11.same htls hwa hap hmem12
  have hmem9_12 : ∀ q, s12.data.dmem.get? q = s9.data.dmem.get? q := fun q ↦
    (hmem12 q).trans ((hmem11 q).trans (hmem10 q))
  have ret12 := ret_tr ret9 fun q _ ↦ hmem9_12 q
  have hat12 : Hooks.HkAt kh (sp - 360#64) 35 s12 :=
    ⟨hpc12, (hrg12 .rsp (by decide)).trans ((hrg11 .rsp (by decide)).trans ((hrg10 .rsp (by decide)).trans
      hat9.rsp)), mp_tr hat9.mapped (by decide) fun q _ ↦ hmem9_12 q⟩
  have hr12_12 : reg s12.data .r12 = 0#64 := (hrg12 .r12 (by decide)).trans ((hrg11 .r12 (by decide)).trans hr12_10)
  -- 35 → 72: the vector empty
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkVec0_run hkh hfb.2.2 hat12 hrax12 hr12_12)) hp12 hm12M hc12 (hKi := KeptIn.a) with
    hrun | ⟨m13, s13, hm13, hm13M, ⟨⟨hat13, h12_13, -, -, -, -, hrsi13, hdf13, hrk13⟩, hso13⟩, hp13, hc13, hd13⟩
  · exact .inl hrun
  have f13 := f12.frame htls hwa hap hfb.1 cB hso13 hat13.mapped
  have ret13 := ret_tr ret12 fun q hq ↦ hrk13 q (hretR q hq)
  -- 72: the call of `drop_glue`
  have hrsp13 : rspOf s13.data = sp - 368#64 + 8#64 := by rw [hat13.rsp]; bv_omega
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfrT (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (plt_callOk hkh hkDrop72 callLeaf_sites.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.le_refl _) hat13.pc hrsp13
        (stkFrame f13.1.stack (o := 368) (len := 120) (by decide) (by decide)).2.1 hnwfT (codeOk hkh))
      hp13 hm13M hc13 (hKi := KeptIn.a) with
    hrun | ⟨m14, s14, hm14, hm14M, ⟨hpc14, hret14, hrsp14, hregs14, hdf14, hso14, hin14, hmf14⟩, hp14, hc14, hd14⟩
  · exact .inl hrun
  have hce14 : CallEnd kh 72 (sp - 368#64) 120 8 s14.pc s13 s14 :=
    ⟨rfl, hret14, hrsp14, hregs14, hdf14, hso14, hin14, hmf14⟩
  have f14 := f13.frame htls hwa hap hfrT cT hso14 hmf14
  have hk14 : ∀ q, ¬ InRange (sp - 368#64) 8 q → s14.data.dmem.get? q = s13.data.dmem.get? q := fun q hq ↦
    callEnd_kept hce14 (Nat.le_refl _) (by simpa using hq)
  have ret14 := ret_tr ret13 fun q hq ↦ hk14 q fun h ↦ by unfold InRange at hq h; bv_omega
  -- `drop_glue`, to its return
  have hrspG : rspOf s14.data = sp - 424#64 + 56#64 := by rw [hrsp14, hat13.rsp]; bv_omega
  have hmG := (stkFrame f14.1.stack (o := 424) (len := 64) (by decide) (by decide)).2.1
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfrG (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.drop0_run hkg hnwG (hpc14.trans (hkg.label (j := 0) rfl)) hrspG
        ((hregs14 .rsi (by decide)).trans hrsi13) hmG))
      hp14 hm14M hc14 (hKi := KeptIn.a) with
    hrun | ⟨m15, s15, hm15, hm15M, ⟨⟨hpc15, hrsp15, hsv15, hdf15, hmap15⟩, hso15⟩, hp15, hc15, hd15⟩
  · exact .inl hrun
  have f15 := f14.frame htls hwa hap hfrG cG hso15 hmap15
  have ret15 := ret_tr ret14 fun q hq ↦ hso15 q fun h ↦ by unfold InRange at hq h; bv_omega
  have hm14r : Mapped s14.data.dmem (sp - 424#64 + 56#64) 8 := fun j hj ↦ by
    have := hmG (56 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hr14 := retOf_wordOf (m := s14.data) (by rw [hrspG]; exact hm14r)
  rw [hrspG] at hr14
  have hat15 : Hooks.HkAt kh (sp - 360#64) 73 s15 :=
    ⟨hpc15.trans (hr14.symm.trans hret14), by rw [hrsp15]; bv_omega,
      (stkFrame f15.1.stack (o := 360) (len := 112) (by decide) (by decide)).2.1⟩
  -- 73 → 85: the epilogue
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkEnd0_run hkh hfb.2.2 hat15
        (hsv15.2.1.trans ((hregs14 .r12 (by decide)).trans h12_13))))
      hp15 hm15M hc15 (hKi := KeptIn.a) with
    hrun | ⟨m16, s16, hm16, hm16M, ⟨⟨hret16, hdf16, hrk16⟩, hso16⟩, hp16, hc16, hd16⟩
  · exact .inl hrun
  have f16 := f15.frame htls hwa hap hfb.1 cB hso16 hret16.mapped
  have ret16 := ret_tr ret15 fun q hq ↦ hrk16 q (hretR q hq)
  -- 85: the return to the shim's 24
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkRet_run hkh hfb.2.2 hret16.pc hret16.rsp hret16.mapped)) hp16 hm16M hc16
      (hKi := KeptIn.a) with
    hrun | ⟨m17, s17, hm17, hm17M, ⟨⟨hpc17, hrsp17, -, hdf17, hmap17⟩, hso17⟩, hp17, hc17, hd17⟩
  · exact .inl hrun
  have f17 := f16.frame htls hwa hap hfb.1 cB hso17 hmap17
  have hpc17' : s17.pc = Host.addrOf (ks + 24) := by
    rw [hpc17, show sp - 360#64 + BitVec.ofNat 64 104 = sp - 256#64 by bv_omega,
      ← ret_word ((stkFrame f16.1.stack (o := 256) (len := 8) (by decide) (by decide)).2.1)]
    exact ret16
  exact .inr ⟨s17, m17, by omega, hm17M, hp17,
    StartAt.atSh24 hks f17.1 hpc17' (by rw [hrsp17]; bv_omega)
      (hdf17.trans (hdf16.trans (hdf15.trans (hdf14.trans (hdf13.trans (hdf12.trans (hdf11.trans (hdf10.trans
        (hdf9.trans hdf8)))))))))
      f17.2.2.2 f17.2.2.1 f17.2.1 hc17 (hd17 (hd16 (hd15 (hd14 (hd13 (hd12 (hd11 (hd10 (hd9 hd8)))))))))⟩

/-- **Stage `20` advances**: from the spawn hooks' 92, back from `register`, through `SPAWN_HOOKS`' setting,
`SpawnHooks::drop` and the empty vector's drop, to the return to the shim's 24 (stage `21`), or the start runs at
`M`. -/
theorem adv_atHk92 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kd kg : Nat} (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 20 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atHk92 _ _ ks kh hks hkh common pc rsp ret r14 r15 rbx df clos hooks current record count dtors =>
  have hnw := common.stack.noWrap
  unfold NoWrap startDepth startFrames at hnw
  -- the regions
  have hfb := stkFrame common.stack (o := 360) (len := 112) (by decide) (by decide)
  obtain ⟨hfrT, -, hnwfT⟩ := stkFrame common.stack (o := 368) (len := 120) (by decide) (by decide)
  obtain ⟨hfrD, -, hnwD⟩ := stkFrame common.stack (o := 424) (len := 176) (by decide) (by decide)
  have retS := (stkFrame common.stack (o := 256) (len := 8) (by decide) (by decide)).1
  have cB := copy_off common.stack (o := 360) (len := 112) (by decide) (by decide)
  have cT := copy_off common.stack (o := 368) (len := 120) (by decide) (by decide)
  have cD := copy_off common.stack (o := 424) (len := 176) (by decide) (by decide)
  have hretR : ∀ q, InRange (sp - 256#64) 8 q → InRange (sp - 360#64 + BitVec.ofNat 64 104) 8 q := fun q hq ↦ by
    unfold InRange at hq ⊢; bv_omega
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcellT := htls _ hh0
  have hcS : ∀ q, InRange (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 9 q → ¬ StackReg rt sp q :=
    fun q hc hs ↦ hap q (ko_tls (hcellT q hc)).2 hs
  have f0 : HkF rt sp tp p wp np L i nl num s.data.dmem := ⟨common, record, current, clos⟩
  -- 92: the state byte `0`
  rcases word_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) (len := 9) (fun q hq ↦ .inr (.inl (hcellT q hq)))
      (fun q hq ↦ .inr (.inl (hcellT q hq))) (fun q hq ↦ hwa.tls_dtors _ hh0 q hq) (Ok₀ := CodePc) (fun _ h ↦ h)
      (fun _ _ ↦ trivial) (Hooks.tls92_run hkh pc r14 (common.tlsMap _ hh0).1 (common.tlsMap _ hh0).2) hp hmM count
      (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, -, hregs1, hdf1, hso1, hmap1, hkeep1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have f1 := f0.cell htls hwa hap hca hso1 hmap1
  have hw1 : WordAt s1.data.dmem (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 8 0 :=
    wa_tr hooks.1 (by decide) fun q hq ↦ hkeep1 q hq
  have ret1 := ret_tr ret fun q hq ↦ hso1 q fun hc ↦ hcS q hc (retS q hq)
  have hat1 : Hooks.HkAt kh (sp - 360#64) 93 s1 :=
    ⟨hpc1, (hregs1 .rsp).trans rsp, mp_tr hfb.2.1 (by decide) fun q hq ↦ hso1 q fun hc ↦ hcS q hc (hfb.1 q hq)⟩
  -- 93 → 19
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkReg_run hkh hfb.2.2 hat1)) hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hat2, hsv2, hdf2, hrk2⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have f2 := f1.frame htls hwa hap hfb.1 cB hso2 hat2.mapped
  have hw2 := wa_tr hw1 (by decide) fun q hq ↦ hso2 q fun hf ↦ hcS q (in_wide hq (by decide)) (hfb.1 q hf)
  have ret2 := ret_tr ret1 fun q hq ↦ hrk2 q (hretR q hq)
  have hr14_2 : reg s2.data .r14 = blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel) :=
    hsv2.2.2.2.1.trans ((hregs1 .r14).trans r14)
  -- 19: the old hooks, `0`
  rcases word_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) (len := 9) (fun q hq ↦ .inr (.inl (hcellT q hq)))
      (fun q hq ↦ .inr (.inl (hcellT q hq))) (fun q hq ↦ hwa.tls_dtors _ hh0 q hq) (Ok₀ := CodePc) (fun _ h ↦ h)
      (fun _ _ ↦ trivial)
      (Hooks.tls19_run hkh hat2.pc hr14_2 (f2.1.tlsMap _ hh0).1 (f2.1.tlsMap _ hh0).2) hp2 hm2M hc2
      (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hpc3, hrax3, hrg3, hdf3, hmem3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have hrax3' : reg s3.data .rax = 0#64 := by rw [hrax3, hw2.2]
  have f3 := f2.same htls hwa hap hmem3
  have ret3 := ret_tr ret2 fun q _ ↦ hmem3 q
  have hat3 : Hooks.HkAt kh (sp - 360#64) 20 s3 :=
    ⟨hpc3, (hrg3 .rsp (by decide)).trans hat2.rsp, mp_tr hat2.mapped (by decide) fun q _ ↦ hmem3 q⟩
  -- 20 → 21: the old hooks into the frame
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkTake_run hkh hfb.2.2 hat3)) hp3 hm3M hc3 (hKi := KeptIn.a) with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hat4, hsv4, hdf4, hrk4, hw4⟩, hso4⟩, hp4, hc4, hd4⟩
  · exact .inl hrun
  rw [hrax3'] at hw4
  have f4 := f3.frame htls hwa hap hfb.1 cB hso4 hat4.mapped
  have ret4 := ret_tr ret3 fun q hq ↦ hrk4 q (hretR q hq)
  have hr14_4 : reg s4.data .r14 = blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel) :=
    hsv4.2.2.2.1.trans ((hrg3 .r14 (by decide)).trans hr14_2)
  have hrbx4 : reg s4.data .rbx = sp - 248#64 + 64#64 :=
    hsv4.1.trans ((hrg3 .rbx (by decide)).trans (hsv2.1.trans ((hregs1 .rbx).trans rbx)))
  -- 21: the closure's hooks into `SPAWN_HOOKS`
  rcases word_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) (len := 9) (fun q hq ↦ .inr (.inl (hcellT q hq)))
      (fun q hq ↦ .inr (.inl (hcellT q hq))) (fun q hq ↦ hwa.tls_dtors _ hh0 q hq) (Ok₀ := CodePc) (fun _ h ↦ h)
      (fun _ _ ↦ trivial)
      (Hooks.tls21_run hkh hat4.pc hr14_4 (f4.1.tlsMap _ hh0).1 (f4.1.tlsMap _ hh0).2) hp4 hm4M hc4
      (hKi := KeptIn.a) with
    hrun | ⟨m5, s5, hm5, hm5M, ⟨hpc5, -, hrg5, hdf5, hso5, hmap5⟩, hp5, hc5, hd5⟩
  · exact .inl hrun
  have f5 := f4.cell htls hwa hap hca hso5 hmap5
  have ret5 := ret_tr ret4 fun q hq ↦ hso5 q fun hc ↦ hcS q hc (retS q hq)
  have hw5 : WordAt s5.data.dmem (sp - 360#64 + BitVec.ofNat 64 8) 8 0 :=
    wa_tr hw4 (by decide) fun q hq ↦ hso5 q fun hc ↦ hcS q hc (hfb.1 q (in_sub (o := 8) hq (by decide) (by decide)))
  have hat5 : Hooks.HkAt kh (sp - 360#64) 22 s5 :=
    ⟨hpc5, (hrg5 .rsp).trans hat4.rsp,
      mp_tr hat4.mapped (by decide) fun q hq ↦ hso5 q fun hc ↦ hcS q hc (hfb.1 q hq)⟩
  -- 22 → 23: RDI the old hooks' word
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkSet_run hkh hfb.2.2 hat5)) hp5 hm5M hc5 (hKi := KeptIn.a) with
    hrun | ⟨m6, s6, hm6, hm6M, ⟨⟨hat6, hsv6, hrdi6, hdf6, hrk6, hk6⟩, hso6⟩, hp6, hc6, hd6⟩
  · exact .inl hrun
  have f6 := f5.frame htls hwa hap hfb.1 cB hso6 hat6.mapped
  have ret6 := ret_tr ret5 fun q hq ↦ hrk6 q (hretR q hq)
  have hw6 := wa_tr hw5 (by decide) fun q hq ↦ hk6 q hq
  -- 23: the call of `SpawnHooks::drop`
  have hrsp6 : rspOf s6.data = sp - 368#64 + 8#64 := by rw [hat6.rsp]; bv_omega
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfrT (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (plt_callOk hkh hkDrop23 callLeaf_sites.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.le_refl _) hat6.pc hrsp6
        (stkFrame f6.1.stack (o := 368) (len := 120) (by decide) (by decide)).2.1 hnwfT (codeOk hkh))
      hp6 hm6M hc6 (hKi := KeptIn.a) with
    hrun | ⟨m7, s7, hm7, hm7M, ⟨hpc7, hret7, hrsp7, hregs7, hdf7, hso7, hin7, hmf7⟩, hp7, hc7, hd7⟩
  · exact .inl hrun
  have hce7 : CallEnd kh 23 (sp - 368#64) 120 8 s7.pc s6 s7 := ⟨rfl, hret7, hrsp7, hregs7, hdf7, hso7, hin7, hmf7⟩
  have hk7 : ∀ q, ¬ InRange (sp - 368#64) 8 q → s7.data.dmem.get? q = s6.data.dmem.get? q := fun q hq ↦
    callEnd_kept hce7 (Nat.le_refl _) (by simpa using hq)
  have f7 := f6.frame htls hwa hap hfrT cT hso7 hmf7
  have ret7 := ret_tr ret6 fun q hq ↦ hk7 q fun h ↦ by unfold InRange at hq h; bv_omega
  have hw7 := wa_tr hw6 (by decide) fun q hq ↦ hk7 q fun h ↦ by unfold InRange at hq h; bv_omega
  -- `SpawnHooks::drop`, to its return
  have hrspD : rspOf s7.data = sp - 424#64 + 56#64 := by rw [hrsp7, hat6.rsp]; bv_omega
  have hmD := (stkFrame f7.1.stack (o := 424) (len := 176) (by decide) (by decide)).2.1
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfrD (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.sd_run hkd hnwD (hpc7.trans (hkd.label (j := 0) rfl)) hrspD
        (by rw [hregs7 .rdi (by decide), hrdi6]; bv_omega) hmD (zero_bytes hw7 (by bv_omega))))
      hp7 hm7M hc7 (hKi := KeptIn.a) with
    hrun | ⟨m8, s8, hm8, hm8M, ⟨⟨hpc8, hrsp8, hsv8, hdf8, hw8, hk8, hmap8⟩, hso8⟩, hp8, hc8, hd8⟩
  · exact .inl hrun
  have f8 := f7.frame htls hwa hap hfrD cD hso8 hmap8
  have ret8 := ret_tr ret7 fun q hq ↦ hk8 q (by unfold InRange at hq ⊢; bv_omega)
  have hm7r : Mapped s7.data.dmem (sp - 424#64 + 56#64) 8 := fun j hj ↦ by
    have := hmD (56 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hr7 := retOf_wordOf (m := s7.data) (by rw [hrspD]; exact hm7r)
  rw [hrspD] at hr7
  have hat8 : Hooks.HkAt kh (sp - 360#64) 24 s8 :=
    ⟨hpc8.trans (hr7.symm.trans hret7), by rw [hrsp8]; bv_omega,
      (stkFrame f8.1.stack (o := 360) (len := 112) (by decide) (by decide)).2.1⟩
  -- 24 → 85 and the return
  rcases hk_dropped hsys hsp hlib hy hFW hstk htls hap hwa hG hcnt hown hkg hks hkh hp8 hm8M hc8
      (hd8 (hd7 (hd6 (hd5 (hd4 (hd3 (hd2 (hd1 dtors)))))))) hat8 f8 ret8
      (hsv8.1.trans ((hregs7 .rbx (by decide)).trans (hsv6.1.trans ((hrg5 .rbx).trans hrbx4))))
      (hdf8.trans (hdf7.trans (hdf6.trans (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans df))))))))
      (zero_bytes hw8 (by bv_omega)) with
    hrun | ⟨s', m', hm', hm'M, hp', hs'⟩
  · exact .inl hrun
  exact .inr (.inr ⟨21, s', m', by decide, by omega, hm'M, hp', hs'⟩)

end

end ProverAsm.Threads.Start
