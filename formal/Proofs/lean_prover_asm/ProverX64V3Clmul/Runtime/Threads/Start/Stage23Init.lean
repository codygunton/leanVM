import ProverX64V3Clmul.Runtime.Threads.Start.Stage23
import ProverX64V3Clmul.Runtime.Threads.Start.HeadCalls
import ProverX64V3Clmul.Runtime.Threads.Start.OnceSegsR
import ProverAsm.Witness.X64.Lanes.Call

/-!
# The start's twenty-fourth stage, second part: the call of `OnceLock::initialize` (threads, a thread's start)

From the loop head's call of `OnceLock<Thread>::initialize` (250) to its return (251), on a worker's start: the record's
`Once` word futex INCOMPLETE `3` (`StartRecord.once`), so `initialize` calls futex `Once::call`, which makes the word
RUNNING, calls the `call_once_force` closure (it moves the handle from the loop frame's slot at 24 into the record's
handle word and leaves `0` in the slot), makes the word COMPLETE `0`, and returns. The frames, below the loop head's
frame at `sp - 376`:

- the call at 250: its return address at `sp - 384`;
- `initialize`'s frame: the 48 bytes at `sp - 424` (its return address at 40), its words at 8 (the closure's data, the
  address of the one at 16), 16 (the value's slot, the loop frame's `sp - 352`) and 24 (the record);
- the call at `initialize`'s 16: its return address at `sp - 432`;
- `Once::call`'s frame: the 112 bytes at `sp - 536` (its return address at 104);
- the closure's frame: the 16 bytes at `sp - 552` (its return address at 8).

Each piece is a walk on these frames and the record's words (`sr_upto`, `mix_upto` on the stack's region and the
record's words, reading the image's words), or a frame walk (`fr_upto`, `frO_upto`).

- `init_in`: 250 → `Once::call`'s entry;
- `once_body`: `Once::call`'s entry → its return into `initialize` (17);
- `init_out`: 17 → 251;
- `hd_init`: the three, 250 → 251.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-! ## Addresses below `sp` -/

section
variable {sp q : BitVec 64}

/-- **Two regions of the start's frames below `sp`, one wholly below the other, are apart** (the 560 bytes from
`sp - 552` not wrapping). -/
theorem stk_off (_hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64) {a la b lb : Nat} (ha : la ≤ a ∧ a ≤ 552)
    (hb : lb ≤ b ∧ b ≤ 552)
    (hd : la + b ≤ a ∨ lb + a ≤ b) (hq : InRange (sp - BitVec.ofNat 64 a) la q) :
    ¬ InRange (sp - BitVec.ofNat 64 b) lb q := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold InRange at hq ⊢
  bv_omega

/-- **A region of the start's frames below `sp` within another.** -/
theorem stk_in (_hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64) {a la b lb : Nat} (_ha : a ≤ 552) (_hb : b ≤ 552)
    (h1 : a ≤ b) (h2 : la + b ≤ lb + a) (hq : InRange (sp - BitVec.ofNat 64 a) la q) :
    InRange (sp - BitVec.ofNat 64 b) lb q := by
  unfold InRange at *
  bv_omega

/-- **Two regions of the start's frames below `sp`, one wholly below the other, are `Apart`.** -/
theorem stk_apart (hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64) {a la b lb : Nat} (ha : la ≤ a ∧ a ≤ 552)
    (hb : lb ≤ b ∧ b ≤ 552) (hd : la + b ≤ a ∨ lb + a ≤ b) :
    Apart (sp - BitVec.ofNat 64 a) la (sp - BitVec.ofNat 64 b) lb := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold Apart
  bv_omega

/-- An address `o` above `sp - a`, as one below `sp`. -/
theorem sp_add {a o c : Nat} (h : c + o = a) (ha : a < 2 ^ 64) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 o = sp - BitVec.ofNat 64 c := by
  subst h
  bv_omega

/-- **The bytes a call did not write** (`plt_callOk`'s: those of its frame from 8 on), as a region. -/
theorem call_kept {d d' : DataMem} {b : BitVec 64} {n : Nat} (hnw : b.toNat + n ≤ 2 ^ 64)
    (h : ∀ j < n, (j < 8 - 8 ∨ 8 ≤ j) → d'.get? (b + BitVec.ofNat 64 j) = d.get? (b + BitVec.ofNat 64 j)) :
    ∀ q, InRange (b + 8#64) (n - 8) q → d'.get? q = d.get? q := by
  intro q hq
  unfold InRange at hq
  have h' := h (q - b).toNat (by bv_omega) (.inr (by bv_omega))
  rwa [show b + BitVec.ofNat 64 (q - b).toNat = q by bv_omega] at h'

end

/-- **The return address a call pushed**, read back where its 8 bytes did not change. -/
theorem pc_ret {m : MachineData} {d : DataMem} (hm : Mapped m.dmem (rspOf m) 8)
    (hd : ∀ q, InRange (rspOf m) 8 q → d.get? q = m.dmem.get? q) :
    Int64.ofBitVec (BitVec.ofNat 64 (wordOf d (rspOf m) 8)) = retOf m := by
  rw [retOf_eq_word, ProverAsm.Witness.X64.Lanes.Call.word_eq hm, (wa_tr ⟨hm, rfl⟩ (by decide) hd).2]

/-- The record's `Once` word is apart from its handle word (the record's 12 bytes not wrapping). -/
theorem once_not_rec [Kraken.Labels] {wp : BitVec 64} {num : Nat}
    (h : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12) {q : BitVec 64}
    (hq : InRange (onceAddr wp num) 4 q) :
    ¬ InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q := by
  unfold NoWrap onceAddr workerBytes workerThread workerOnce InRange at *
  bv_omega

/-- `wordOf` of a memory equal everywhere. -/
theorem wordOf_all {d d' : DataMem} (h : ∀ q, d'.get? q = d.get? q) (a : BitVec 64) (n : Nat) :
    wordOf d' a n = wordOf d a n := by
  unfold wordOf
  simp only [h]

/-- `frW` of a memory equal everywhere. -/
theorem frW_all {d d' : DataMem} (h : ∀ q, d'.get? q = d.get? q) (fb : BitVec 64) (o : Nat) :
    Once.frW d' fb o = Once.frW d fb o := by
  unfold Once.frW
  rw [wordOf_all h]

/-- `frW` of a memory equal on the word's bytes. -/
theorem frW_tr {d d' : DataMem} {fb : BitVec 64} {o : Nat} (hm : Mapped d (fb + BitVec.ofNat 64 o) 8)
    (h : ∀ q, InRange (fb + BitVec.ofNat 64 o) 8 q → d'.get? q = d.get? q) :
    Once.frW d' fb o = Once.frW d fb o := by
  unfold Once.frW
  rw [(wa_tr ⟨hm, rfl⟩ (by decide) h).2]

/-- **The saved words of `Once::call`'s frame, carried** where the frame's bytes did not change. -/
theorem osaved_tr {d d' : DataMem} {fb : BitVec 64} {v : MachineData} (hs : Once.OSaved d fb v)
    (hm : Mapped d fb 112) (h : ∀ q, InRange fb 112 q → d'.get? q = d.get? q) : Once.OSaved d' fb v := by
  have k : ∀ o, o + 8 ≤ 112 → Once.frW d' fb o = Once.frW d fb o := fun o ho ↦
    frW_tr (fun j hj ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (o + j) (by omega))
      fun q hq ↦ h q (in_sub hq ho (by decide))
  exact ⟨(k 56 (by decide)).trans hs.rbx, (k 64 (by decide)).trans hs.r12, (k 72 (by decide)).trans hs.r13,
    (k 80 (by decide)).trans hs.r14, (k 88 (by decide)).trans hs.r15, (k 96 (by decide)).trans hs.rbp⟩

/-- A word of `Once::call`'s frame that a walk kept (`frW`), mapped after it. -/
theorem frW_word {d d' : DataMem} {fb : BitVec 64} {o x : Nat} (h : Once.frW d' fb o = Once.frW d fb o)
    (hw : WordAt d (fb + BitVec.ofNat 64 o) 8 x) (hm : Mapped d' (fb + BitVec.ofNat 64 o) 8) :
    WordAt d' (fb + BitVec.ofNat 64 o) 8 x := by
  refine ⟨hm, ?_⟩
  have h' := congrArg BitVec.toNat h
  unfold Once.frW at h'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 _ _),
    Nat.mod_eq_of_lt (wordOf_lt8 _ _)] at h'
  rw [h', hw.2]

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hlib : TextOk lib)
  {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
  {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
  (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
  (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
  (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
  (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
  (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
  (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
include hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown

/-- **A walk on the start's stack and the record's words, up to `M`** (`mix_upto`): its reads in those and the
image's words, its writes in those. The start runs at `M`, or the walk ended at `m'` with the bytes outside its
writes kept. -/
theorem sr_upto {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, Rd q → StackReg rt sp q ∨ RecW wp num q ∨ StartImage q)
    (hWr : ∀ q, Wr q → StackReg rt sp q ∨ RecW wp num q) {Ok₀ : Int64 → Prop}
    (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc) {Q : MachineState → Prop}
    {s : MachineState} {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ (Q s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  have hK : ∀ q, StackReg rt sp q ∨ RecW wp num q ∨ StartImage q → StartKept L i box tp dp p wp np nl num q :=
    fun q h ↦ by
      rcases h with h | (h | h) | h
      · exact .inl (hstk q h)
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact KeptIn.a.img q h
  have hW : ∀ q, StackReg rt sp q ∨ RecW wp num q → StartWr L i box tp wp num q := fun q h ↦ by
    rcases h with h | h | h
    · exact .inl (hstk q h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  exact mix_upto hsys hsp hlib hy hG hcnt hown hFW (Rd := Rd) (Wr := Wr)
    (fun q h ↦ hK q (h.elim (hRd q) fun h ↦ (hWr q h).elim .inl fun h ↦ .inr (.inl h)))
    (fun q h ↦ hW q (hWr q h))
    (fun q h hd ↦ (hWr q h).elim (fun hs ↦ hap q (off_dtors hd) hs) fun hr ↦ rec_dtors hwa q hr hd)
    (fun q h ht ↦ (hWr q h).elim (fun hs ↦ hap q (off_tp (in_wide ht (by decide))) hs)
      fun hr ↦ rec_tp hwa q hr (in_wide ht (by decide)))
    hpl (eventually_keepOk h) hp hmM hc (hKi := KeptIn.a) (hWr₀ := fun _ h ↦ h)

omit hFW in
/-- **A walk on the start's stack and the record's words within a write set `Wr₀` off `F`** (`sr_upto` for any
`Wr₀ ⊆ StartWr`): the start runs at `M`, or the walk ended at `m'` with the bytes outside its writes kept. -/
theorem srW_upto {Wr₀ : BitVec 64 → Prop} (hFW₀ : ∀ q, Wr₀ q → ¬ F q)
    (hWr₀ : ∀ q, Wr₀ q → StartWr L i box tp wp num q) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, Rd q → StackReg rt sp q ∨ RecW wp num q ∨ StartImage q)
    (hWr : ∀ q, Wr q → StackReg rt sp q ∨ RecW wp num q) (hW : ∀ q, Wr q → Wr₀ q) {Ok₀ : Int64 → Prop}
    (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc) {Q : MachineState → Prop}
    {s : MachineState} {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ (Q s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  have hK : ∀ q, StackReg rt sp q ∨ RecW wp num q ∨ StartImage q → StartKept L i box tp dp p wp np nl num q :=
    fun q h ↦ by
      rcases h with h | (h | h) | h
      · exact .inl (hstk q h)
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact KeptIn.a.img q h
  exact mix_upto hsys hsp hlib hy hG hcnt hown hFW₀ (Rd := Rd) (Wr := Wr)
    (fun q h ↦ hK q (h.elim (hRd q) fun h ↦ (hWr q h).elim .inl fun h ↦ .inr (.inl h))) hW
    (fun q h hd ↦ (hWr q h).elim (fun hs ↦ hap q (off_dtors hd) hs) fun hr ↦ rec_dtors hwa q hr hd)
    (fun q h ht ↦ (hWr q h).elim (fun hs ↦ hap q (off_tp (in_wide ht (by decide))) hs)
      fun hr ↦ rec_tp hwa q hr (in_wide ht (by decide)))
    hpl (eventually_keepOk h) hp hmM hc (hKi := KeptIn.a) (hWr₀ := hWr₀)

omit hFW in
/-- **From the call of `initialize` (250) to `Once::call`'s entry**: the call, `initialize`'s head to its call of
`Once::call` (`iHead3R_run`, the word `3` read only) and that call, writing within `StartWrO`. `initialize`'s frame
holds the closure's data and environment, the return addresses are at `sp - 384` (to 251) and `sp - 432` (to
`initialize`'s 17). -/
theorem init_in (hFWO : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F q) {kl ki ko : Nat}
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hrn : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (hat : HAt kl (sp - 376#64) p 250 s) (hst : StartStack s.data.dmem rt sp)
    (hrdi : reg s.data .rdi = wp + BitVec.ofNat 64 num * 24#64) (hrsi : reg s.data .rsi = sp - 352#64)
    (honce : WordAt s.data.dmem (onceAddr wp num) 4 3) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        Once.OEntry ko (sp - 536#64) (onceAddr wp num) s' ∧ retOf s'.data = Host.addrOf (ki + 17) ∧
        reg s'.data .rsi = sp - 416#64 ∧ reg s'.data .rdx = (Kraken.label! handleVtableLabel).toBitVec ∧
        (∀ g, g ≠ .rsp → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rax → g ≠ .rcx → reg s'.data g = reg s.data g) ∧
        s'.data.df = s.data.df ∧
        WordAt s'.data.dmem (sp - 416#64) 8 (sp - 408#64).toNat ∧
        WordAt s'.data.dmem (sp - 408#64) 8 (sp - 352#64).toNat ∧
        WordAt s'.data.dmem (sp - 400#64) 8 (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)).toNat ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 3 ∧
        (∃ x, WordAt s'.data.dmem (sp - 384#64) 8 x ∧ Int64.ofBitVec (BitVec.ofNat 64 x) = Host.addrOf (kl + 251)) ∧
        Mapped s'.data.dmem (sp - 424#64) 48 ∧
        SameOutside s.data.dmem s'.data.dmem
          (fun q ↦ InRange (sp - 432#64) 56 q ∨ InRange (onceAddr wp num) 4 q) := by
  have hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64 := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).2.2
  have hok : ∀ pc, HeadPc pc → StartPlace lib pc := fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he
  have hwn := once_noWrap hrn
  have hoff : ∀ q, InRange (onceAddr wp num) 4 q → ¬ StackReg rt sp q := fun q hq ↦ hap q (ko_once hq).2
  -- 250: the call of `initialize`
  obtain ⟨hfc, hmfc, hnwfc⟩ := stkFrame hst (o := 384) (len := 136) (by decide) (by decide)
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFWO hstk hap hfc (Ok₀ := HeadPc) hok
      (plt_callOk hkl hdInit250 callLeaf_init250 (Nat.le_refl _) hat.pc (by rw [hat.rsp]; bv_omega) hmfc hnwfc
        (headPc_cons hkl)) hp hmM hc (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hret1, hrsp1, hregs1, hdf1, hso1, hk1, hmf1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hrsp1' : rspOf s1.data = sp - 384#64 := by rw [hrsp1, hat.rsp]; bv_omega
  -- `initialize`'s head (entry → 16), its frame the 48 bytes at `sp - 424`
  obtain ⟨hfI, hmfI, hnwI⟩ := stkFrame hst (o := 424) (len := 48) (by decide) (by decide)
  have hapIW : Apart (sp - 424#64) 48 (onceAddr wp num) 4 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦ hoff _ (LibcWitness.inRange_ofNat hj (by decide)) (hfI _ hf)
  have hmI1 : Mapped s1.data.dmem (sp - 424#64) 48 := fun j hj ↦ by
    by_cases h : j < 40
    · rw [hso1 _ (stk_off hsz (a := 424) (la := 40) (b := 384) (lb := 136) (by decide) (by decide) (.inl (by decide))
        (LibcWitness.inRange_ofNat h (by decide)))]
      exact hmfI j hj
    · have h' := hmf1 (j - 40) (by omega)
      rwa [show sp - 384#64 + BitVec.ofNat 64 (j - 40) = sp - 424#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have h3_1 : WordAt s1.data.dmem (onceAddr wp num) 4 3 :=
    wa_off hso1 (by decide) (fun q hq hx ↦ hoff q hq (hfc q hx)) honce
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hG hcnt hown hFWO (fun _ h ↦ h.wr)
      (Rd := IIn (sp - 424#64) (onceAddr wp num)) (Wr := InRange (sp - 424#64) 48)
      (fun q h ↦ by rcases h with h | h; exacts [.inl (hfI q h), .inr (.inl (.inr h))])
      (fun q h ↦ .inl (hfI q h)) (fun q h ↦ .inl (hstk q (hfI q h)))
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (iHead3R_run hki hnwI hwn hapIW (hpc1.trans (hki.label (j := 0) rfl)) (by rw [hrsp1']; bv_omega)
        (by rw [hregs1 .rdi (by decide), hrdi]; unfold onceAddr workerBytes workerOnce; bv_omega) hmI1 h3_1)
      hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hpc2, hrsp2, hrdi2, hrsi2, hrdx2, hregs2, hdf2, hw8, hw16, hw24, honce2, hmI2,
      hfk2⟩, hso2'⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have hso2 : SameOutside s1.data.dmem s2.data.dmem (IIn (sp - 424#64) (onceAddr wp num)) := fun q hq ↦
    hso2' q fun h ↦ hq (.inl h)
  -- 16: the call of `Once::call`, its return address at `sp - 432`
  obtain ⟨hfc16, hmfc16, hnwfc16⟩ := stkFrame hst (o := 432) (len := 56) (by decide) (by decide)
  have hnotI : ∀ q, InRange (sp - 432#64) 8 q → ¬ IIn (sp - 424#64) (onceAddr wp num) q := fun q hq hx ↦ by
    rcases hx with hx | hx
    · exact stk_off hsz (a := 432) (la := 8) (b := 424) (lb := 48) (by decide) (by decide) (.inl (by decide)) hq hx
    · exact hoff q hx (hfc16 q (stk_in hsz (a := 432) (la := 8) (b := 432) (lb := 56) (by decide) (by decide)
        (by decide) (by decide) hq))
  have hm16 : Mapped s2.data.dmem (sp - 432#64) 56 := fun j hj ↦ by
    by_cases h : j < 8
    · have hq : InRange (sp - 432#64) 8 (sp - 432#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat h (by decide)
      rw [hso2 _ (hnotI _ hq), hso1 _ (stk_off hsz (a := 432) (la := 8) (b := 384) (lb := 136) (by decide)
        (by decide) (.inl (by decide)) hq)]
      exact hmfc16 j hj
    · have h' := hmI2 (j - 8) (by omega)
      rwa [show sp - 424#64 + BitVec.ofNat 64 (j - 8) = sp - 432#64 + BitVec.ofNat 64 j by bv_omega] at h'
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFWO hstk hap hfc16 (Ok₀ := CodePc) (fun _ h ↦ h)
      (fun _ _ ↦ trivial)
      (plt_callOk hki iCall16 callLeaf_iCall16 (Nat.le_refl _) hpc2 (by rw [hrsp2]; bv_omega) hm16 hnwfc16
        (codeOk hki)) hp2 hm2M hc2 (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hpc3, hret3, hrsp3, hregs3, hdf3, hso3, hk3, hmf3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have hk3' := call_kept hnwfc16 hk3
  have hI3 : ∀ q, InRange (sp - 424#64) 48 q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q hq ↦
    hk3' q (by rw [show sp - 432#64 + 8#64 = sp - 424#64 by bv_omega]; exact hq)
  -- the words, at `s3`
  have e8 : sp - 424#64 + BitVec.ofNat 64 8 = sp - 416#64 := sp_add rfl (by decide)
  have e16 : sp - 424#64 + BitVec.ofNat 64 16 = sp - 408#64 := sp_add rfl (by decide)
  have e24 : sp - 424#64 + BitVec.ofNat 64 24 = sp - 400#64 := sp_add rfl (by decide)
  have hin : ∀ c, c + 8 ≤ 48 → ∀ q, InRange (sp - 424#64 + BitVec.ofNat 64 c) 8 q → InRange (sp - 424#64) 48 q :=
    fun c hc q hq ↦ in_sub hq hc (by decide)
  have w8 := wa_tr hw8 (by decide) fun q hq ↦ hI3 q (hin 8 (by decide) q hq)
  have w16 := wa_tr hw16 (by decide) fun q hq ↦ hI3 q (hin 16 (by decide) q hq)
  have w24 := wa_tr hw24 (by decide) fun q hq ↦ hI3 q (hin 24 (by decide) q hq)
  rw [e8, e16] at w8
  rw [e16, hregs1 .rsi (by decide), hrsi] at w16
  rw [e24, hregs1 .rdi (by decide), hrdi, rec_addr] at w24
  -- the return address to 251, at `sp - 384`
  have hq384 : ∀ q, InRange (sp - 384#64) 8 q → s3.data.dmem.get? q = s1.data.dmem.get? q := fun q hq ↦
    (hI3 q (stk_in hsz (a := 384) (la := 8) (b := 424) (lb := 48) (by decide) (by decide) (by decide) (by decide)
      hq)).trans (hfk2 q (by rw [sp_add (a := 424) (o := 40) (c := 384) rfl (by decide)]; exact hq))
  have hm384 : Mapped s1.data.dmem (sp - 384#64) 8 := fun j hj ↦ hmf1 j (by omega)
  have hx384 : Int64.ofBitVec (BitVec.ofNat 64 (wordOf s3.data.dmem (sp - 384#64) 8)) = Host.addrOf (kl + 251) := by
    have h := pc_ret (m := s1.data) (d := s3.data.dmem) (by rw [hrsp1']; exact hm384) (by rw [hrsp1']; exact hq384)
    rw [hrsp1', hret1] at h
    exact h.trans (congrArg Host.addrOf (by omega))
  -- `Once::call`'s frame, the 112 bytes at `sp - 536`
  obtain ⟨hfO, hmfO, -⟩ := stkFrame hst (o := 536) (len := 112) (by decide) (by decide)
  have hmO3 : Mapped s3.data.dmem (sp - 536#64) 112 := fun j hj ↦ by
    by_cases h : j < 104
    · have hq : InRange (sp - 536#64) 104 (sp - 536#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat h (by decide)
      have hqs := hfO _ (stk_in hsz (a := 536) (la := 104) (b := 536) (lb := 112) (by decide) (by decide)
        (by decide) (by decide) hq)
      rw [hso3 _ (stk_off hsz (a := 536) (la := 104) (b := 432) (lb := 56) (by decide) (by decide)
          (.inl (by decide)) hq),
        hso2 _ (fun hx ↦ by
          rcases hx with hx | hx
          exacts [stk_off hsz (a := 536) (la := 104) (b := 424) (lb := 48) (by decide) (by decide)
            (.inl (by decide)) hq hx, hoff _ hx hqs]),
        hso1 _ (stk_off hsz (a := 536) (la := 104) (b := 384) (lb := 136) (by decide) (by decide)
          (.inl (by decide)) hq)]
      exact hmfO j hj
    · have h' := hmf3 (j - 104) (by omega)
      rwa [show sp - 432#64 + BitVec.ofNat 64 (j - 104) = sp - 536#64 + BitVec.ofNat 64 j by bv_omega] at h'
  -- the memory from `s` to `s3`
  have hk1' := call_kept hnwfc hk1
  have hso : SameOutside s.data.dmem s3.data.dmem
      (fun q ↦ InRange (sp - 432#64) 56 q ∨ InRange (onceAddr wp num) 4 q) := fun q hq ↦ by
    have hq1 : ¬ InRange (sp - 432#64) 56 q := fun h ↦ hq (.inl h)
    have hq2 : ¬ InRange (onceAddr wp num) 4 q := fun h ↦ hq (.inr h)
    rw [hso3 q hq1,
      hso2 q fun h ↦ by
        rcases h with h | h
        exacts [hq1 (stk_in hsz (a := 424) (la := 48) (b := 432) (lb := 56) (by decide) (by decide) (by decide)
          (by decide) h), hq2 h]]
    by_cases h8 : InRange (sp - 384#64) 136 q
    · by_cases h8' : InRange (sp - 384#64) 8 q
      · exact absurd (stk_in hsz (a := 384) (la := 8) (b := 432) (lb := 56) (by decide) (by decide) (by decide)
          (by decide) h8') hq1
      · exact hk1' q (by unfold InRange at h8 h8' ⊢; bv_omega)
    · exact hso1 q h8
  have e8' : sp - 424#64 + BitVec.ofNat 64 8 = sp - 416#64 := e8
  refine .inr ⟨m3, s3, by omega, hm3M, hp3, hc3, fun h ↦ hd3 (hd2 (hd1 h)),
    ⟨hpc3.trans (hko.label (j := 0) rfl), by rw [hrsp3, hrsp2]; bv_omega, (hregs3 .rdi (by decide)).trans hrdi2,
      hmO3, (wa_off hso3 (by decide) (fun q hq hx ↦ hoff q hq (hfc16 q hx)) honce2).1⟩,
    hret3.trans (congrArg Host.addrOf (by omega)), by rw [hregs3 .rsi (by decide), hrsi2, e8'],
    (hregs3 .rdx (by decide)).trans hrdx2,
    fun g h1 h2 h3 h4 h5 h6 ↦ (hregs3 g h1).trans ((hregs2 g h1 h2 h3 h4 h5 h6).trans (hregs1 g h1)),
    hdf3.trans (hdf2.trans hdf1), w8, w16, w24,
    wa_off hso3 (by decide) (fun q hq hx ↦ hoff q hq (hfc16 q hx)) honce2,
    ⟨wordOf s3.data.dmem (sp - 384#64) 8, ⟨mp_tr hm384 (by decide) hq384, rfl⟩, hx384⟩,
    mp_tr hmI2 (by decide) hI3, hso⟩

/-- **Futex `Once::call`, from its entry to its return into `initialize` (17)**: its prologue, the GOT loads, the
`lock cmpxchgl` (INCOMPLETE `3` to RUNNING `1`), the call of the `call_once_force` closure through the handle
closure's vtable (the closure moves the handle from the loop frame's slot `sp - 352` into the record's handle word and
leaves `0` in the slot), the `xchgl` of COMPLETE `0` (no waiter) and the return; R13 to R15 restored, no byte changed
outside `Once::call`'s and the closure's frames, the closure's environment, the slot and the record's words. -/
theorem once_body {ki ko kc : Nat} (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hrn : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12)
    (hgn : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hvn : NoWrap (addrOf handleVtableLabel + 32#64) 8) (htp0 : tp ≠ 0)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (he : Once.OEntry ko (sp - 536#64) (onceAddr wp num) s) (hret : retOf s.data = Host.addrOf (ki + 17))
    (hrsi : reg s.data .rsi = sp - 416#64) (hrdx : reg s.data .rdx = (Kraken.label! handleVtableLabel).toBitVec)
    (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem)
    (ha : WordAt s.data.dmem (sp - 416#64) 8 (sp - 408#64).toNat)
    (he0 : WordAt s.data.dmem (sp - 408#64) 8 (sp - 352#64).toNat)
    (he8 : WordAt s.data.dmem (sp - 400#64) 8 (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)).toNat)
    (honce : WordAt s.data.dmem (onceAddr wp num) 4 3) (hslot : WordAt s.data.dmem (sp - 352#64) 8 tp.toNat)
    (hmI : Mapped s.data.dmem (sp - 424#64) 48) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        s'.pc = Host.addrOf (ki + 17) ∧ rspOf s'.data = sp - 424#64 ∧ reg s'.data .r13 = reg s.data .r13 ∧
        reg s'.data .r14 = reg s.data .r14 ∧ reg s'.data .r15 = reg s.data .r15 ∧ s'.data.df = s.data.df ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 0 ∧
        WordAt s'.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat ∧
        WordAt s'.data.dmem (sp - 352#64) 8 0 ∧ Mapped s'.data.dmem (sp - 424#64) 48 ∧
        Mapped s'.data.dmem (sp - 552#64) 128 ∧
        SameOutside s.data.dmem s'.data.dmem
          (fun q ↦ InRange (sp - 552#64) 160 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) := by
  have hst := f.stack
  have hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64 := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).2.2
  have hwn := once_noWrap hrn
  have hoff : ∀ q, InRange (onceAddr wp num) 4 q → ¬ StackReg rt sp q := fun q hq ↦ hap q (ko_once hq).2
  have hroff : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q → ¬ StackReg rt sp q :=
    fun q hq ↦ hap q (ko_rec hq).2
  have hioff : ∀ q, StartImage q → ¬ StackReg rt sp q := fun q hq ↦ hap q (off_img hq)
  obtain ⟨hfO, hmfO, hnwO⟩ := stkFrame hst (o := 536) (len := 112) (by decide) (by decide)
  have hapOW : Apart (sp - 536#64) 112 (onceAddr wp num) 4 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hoff _ (LibcWitness.inRange_ofNat hj (by decide)) (hfO _ hf)
  have hOs : ∀ q, Once.OIn (sp - 536#64) (onceAddr wp num) q → StackReg rt sp q ∨ RecW wp num q := fun q h ↦ by
    rcases h with h | h
    exacts [.inl (hfO q h), .inr (.inr h)]
  -- a stack region apart from `Once::call`'s frame is off its walks' bytes
  have hnO : ∀ a la, la ≤ a → a ≤ 552 → (la + 536 ≤ a ∨ 112 + a ≤ 536) → ∀ q,
      InRange (sp - BitVec.ofNat 64 a) la q → ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q :=
    fun a la h1 h2 hd q hq hx ↦ by
      rcases hx with hx | hx
      · exact stk_off hsz (a := a) (la := la) (b := 536) (lb := 112) ⟨h1, h2⟩ (by decide) hd hq hx
      · have hs : StackReg rt sp q := stk_in hsz (a := a) (la := la) (b := 552) (lb := 560) h2 (by decide)
          (by omega) (by omega) hq |> fun h ↦ (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).1 q h
        exact hoff q hx hs
  have hiO : ∀ q, StartImage q → ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun q hi hx ↦ by
    rcases hx with hx | hx
    exacts [hioff q hi (hfO q hx), (rec_reads hwa q (.inr hx)).2 hi]
  have hrO : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q →
      ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun q hq hx ↦ by
    rcases hx with hx | hx
    exacts [hroff q hq (hfO q hx), once_not_rec hrn hx hq]
  -- 0 → 14: the prologue
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown (Rd := Once.OIn (sp - 536#64) (onceAddr wp num))
      (Wr := Once.OIn (sp - 536#64) (onceAddr wp num)) (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) hOs
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oHead_run hko hnwO hwn hapOW he) hp hmM hc with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hat1, hsv1, hf24, hf16, hr12, -, -, -, hw1, hdf1, hfr1⟩, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hmem1 : ∀ q, StartImage q → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hi ↦ hso1 q (hiO q hi)
  -- 14, 15: the GOT loads of `syscall` and `__errno_location`
  have hls : "syscall" ∈ startRtSyms := by simp [startRtSyms]
  have hle : "__errno_location" ∈ threadSyms := by simp [threadSyms]
  have hsys1 := wa_tr (f.rtGot _ hls) (by decide) fun q hq ↦ hmem1 q (.inr (.inl ⟨_, hls, hq⟩))
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown (Rd := InRange (gotAddr "syscall") 8)
      (Wr := fun _ ↦ False) (fun q h ↦ .inr (.inr (.inr (.inl ⟨_, hls, h⟩)))) (fun _ h ↦ h.elim)
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (oGot_run hko (.inl ⟨rfl, rfl, rfl⟩) hat1.pc hsys1 hsys1.1 (hgn _ (List.mem_append_right _ hls)))
      hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hpc2, -, hregs2, hdf2, hmem2⟩, -⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have herr2 := wa_tr (f.image.1 _ hle) (by decide) fun q hq ↦
    (hmem2 q).trans (hmem1 q (.inl ⟨_, hle, hq⟩))
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown (Rd := InRange (gotAddr "__errno_location") 8)
      (Wr := fun _ ↦ False) (fun q h ↦ .inr (.inr (.inl ⟨_, hle, h⟩))) (fun _ h ↦ h.elim)
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (oGot_run hko (.inr ⟨rfl, rfl, rfl⟩) (hpc2.trans (congrArg Host.addrOf (by omega))) herr2 herr2.1
        (hgn _ (List.mem_append_left _ hle)))
      hp2 hm2M hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨⟨hpc3, -, hregs3, hdf3, hmem3⟩, -⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have hm31 : ∀ q, s3.data.dmem.get? q = s1.data.dmem.get? q := fun q ↦ (hmem3 q).trans (hmem2 q)
  have hreg31 : ∀ g, g ≠ .r14 → g ≠ .r15 → reg s3.data g = reg s1.data g := fun g h1 h2 ↦
    (hregs3 g h2).trans (hregs2 g h1)
  have hat3 : Once.OAt ko (sp - 536#64) (onceAddr wp num) 16 s3 :=
    ⟨hpc3.trans (congrArg Host.addrOf (by omega)), (hreg31 .rsp (by decide) (by decide)).trans hat1.rsp,
      (hreg31 .rbp (by decide) (by decide)).trans hat1.rbp, (hreg31 .rbx (by decide) (by decide)).trans hat1.rbx,
      mp_tr hat1.mapped (by decide) fun q _ ↦ hm31 q, mp_tr hat1.once (by decide) fun q _ ↦ hm31 q⟩
  -- 16 → 20, 20 → 76: the state's loop, RUNNING, the closure's call
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown (Rd := Once.OIn (sp - 536#64) (onceAddr wp num))
      (Wr := Once.OIn (sp - 536#64) (onceAddr wp num)) (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) hOs
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oJmp_run hko hnwO hwn hapOW hat3 (osaved_tr hsv1 hat1.mapped fun q _ ↦ hm31 q)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hat4, hsv4, hregs4, hw4, hf16_4, hf24_4, hdf4, hfr4⟩, hso4⟩, hp4, hc4, hd4⟩
  · exact .inl hrun
  have h3_4 : wordOf s4.data.dmem (onceAddr wp num) 4 = 3 := by
    rw [hw4, wordOf_all hm31, hw1, honce.2]
  have h12_4 : reg s4.data .r12 = 3#64 := by
    rw [hregs4 .r12 (by decide) (by decide) (by decide), hreg31 .r12 (by decide) (by decide), hr12, honce.2]
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown (Rd := Once.OIn (sp - 536#64) (onceAddr wp num))
      (Wr := Once.OIn (sp - 536#64) (onceAddr wp num)) (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) hOs
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oLoop_run hko hnwO hwn hapOW hat4 h12_4 h3_4 hsv4) hp4 hm4M hc4 with
    hrun | ⟨m5, s5, hm5, hm5M, ⟨⟨hat5, hone5, hrsi5, hrdi5, hrax5, hst5, -, hsv5, -, -, -, -, hdf5, hfr5⟩, hso5⟩,
      hp5, hc5, hd5⟩
  · exact .inl hrun
  -- the memory from `s` to `s5`, off `Once::call`'s bytes
  have hm5 : ∀ q, ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q → s5.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ by rw [hso5 q hq, hso4 q hq, hm31 q, hso1 q hq]
  -- 76: the call of the closure through the vtable's slot
  have e544 : sp - 536#64 - 8#64 = sp - 544#64 := by bv_omega
  obtain ⟨hfC, hmfC, hnwC⟩ := stkFrame hst (o := 544) (len := 120) (by decide) (by decide)
  have hvt : ∀ q, InRange (addrOf handleVtableLabel + 32#64) 8 q → StartImage q := fun q hq ↦
    .inr (.inr (.inr (.inl hq)))
  have hslot5 := wa_tr f.image.2.2.1 (by decide) fun q hq ↦ hm5 q (hiO q (hvt q hq))
  have hmC5 : Mapped s5.data.dmem (sp - 544#64) 120 := fun j hj ↦ by
    by_cases h : j < 8
    · rw [hm5 _ (hnO 544 8 (by decide) (by decide) (.inl (by decide)) _
        (LibcWitness.inRange_ofNat h (by decide)))]
      exact hmfC j hj
    · have h' := hat5.mapped (j - 8) (by omega)
      rwa [show sp - 536#64 + BitVec.ofNat 64 (j - 8) = sp - 544#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have hapCV : Apart (sp - 544#64) 120 (addrOf handleVtableLabel + 32#64) 8 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hioff _ (hvt _ (LibcWitness.inRange_ofNat hj (by decide))) (hfC _ hf)
  have hax5 : reg s5.data .rax + 32#64 = addrOf handleVtableLabel + 32#64 := by
    rw [hrax5, hf16_4, frW_all hm31, hf16, hrdx]
    rfl
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown
      (fun q h ↦ by
        rcases h with h | h
        · rw [e544] at h; exact .inl (hfC q h)
        · exact .inr (.inr (hvt q h)))
      (fun q h ↦ by rw [e544] at h; exact .inl (hfC q h))
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (oCall76_run hko hat5.pc hat5.rsp hax5 hslot5 hvn (by rw [e544]; exact hmC5) (by rw [e544]; exact hnwC)
        (by rw [e544]; exact hapCV)) hp5 hm5M hc5 with
    hrun | ⟨m6, s6, hm6, hm6M, ⟨⟨hpc6, hret6, hrsp6, hregs6, hdf6, hmC6, hfk6⟩, hso6⟩, hp6, hc6, hd6⟩
  · exact .inl hrun
  rw [e544] at hso6 hmC6 hrsp6
  have hm6 : ∀ q, ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q → ¬ InRange (sp - 544#64) 120 q →
      s6.data.dmem.get? q = s.data.dmem.get? q := fun q h1 h2 ↦ (hso6 q h2).trans (hm5 q h1)
  -- the closure: the handle into the record, `0` into the slot and the environment
  have hnC : ∀ a la, la ≤ a → a ≤ 552 → (la + 544 ≤ a ∨ 120 + a ≤ 544) → ∀ q,
      InRange (sp - BitVec.ofNat 64 a) la q → ¬ InRange (sp - 544#64) 120 q :=
    fun a la h1 h2 hd q hq ↦ stk_off hsz (a := a) (la := la) (b := 544) (lb := 120) ⟨h1, h2⟩ (by decide) hd hq
  have hI6 : ∀ q, InRange (sp - 424#64) 48 q → s6.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hm6 q (hnO 424 48 (by decide) (by decide) (.inr (by decide)) q hq)
      (hnC 424 48 (by decide) (by decide) (.inr (by decide)) q hq)
  have hV6 : ∀ q, InRange (sp - 352#64) 8 q → s6.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hm6 q (hnO 352 8 (by decide) (by decide) (.inr (by decide)) q hq)
      (hnC 352 8 (by decide) (by decide) (.inr (by decide)) q hq)
  have hR6 : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q →
      s6.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hm6 q (hrO q hq) fun hx ↦ hroff q hq (hfC q hx)
  have hinI : ∀ c, c + 8 ≤ 48 → ∀ q, InRange (sp - BitVec.ofNat 64 (424 - c)) 8 q → InRange (sp - 424#64) 48 q :=
    fun c hc q hq ↦ stk_in hsz (a := 424 - c) (la := 8) (b := 424) (lb := 48) (by omega) (by decide) (by omega)
      (by omega) hq
  have ha6 := wa_tr ha (by decide) fun q hq ↦ hI6 q (hinI 8 (by decide) q hq)
  have he06 := wa_tr he0 (by decide) fun q hq ↦ hI6 q (hinI 16 (by decide) q hq)
  have he86 := wa_tr he8 (by decide) fun q hq ↦ hI6 q (hinI 24 (by decide) q hq)
  have hslot6 := wa_tr hslot (by decide) hV6
  obtain ⟨hfK, hmfK, hnwK⟩ := stkFrame hst (o := 552) (len := 16) (by decide) (by decide)
  have hmK6 : Mapped s6.data.dmem (sp - 552#64) 16 := fun j hj ↦ by
    by_cases h : j < 8
    · have hq : InRange (sp - 552#64) 8 (sp - 552#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat h (by decide)
      rw [hm6 _ (hnO 552 8 (by decide) (by decide) (.inl (by decide)) _ hq)
        (hnC 552 8 (by decide) (by decide) (.inl (by decide)) _ hq)]
      exact hmfK j hj
    · have h' := hmC6 (j - 8) (by omega)
      rwa [show sp - 544#64 + BitVec.ofNat 64 (j - 8) = sp - 552#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have hmE6 : Mapped s6.data.dmem (sp - 408#64) 16 := fun j hj ↦ by
    by_cases h : j < 8
    · exact he06.1 j h
    · have h' := he86.1 (j - 8) (by omega)
      rwa [show sp - 400#64 + BitVec.ofNat 64 (j - 8) = sp - 408#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have hrnw : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 := by
    unfold NoWrap at hrn ⊢; omega
  have hsA : ∀ a la, 0 < la → la ≤ a → a ≤ 552 → Apart (sp - BitVec.ofNat 64 a) la
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 := fun a la h0 h1 h2 ↦
    apart_of_not (by decide) h0 fun j hj hf ↦
      hroff _ (LibcWitness.inRange_ofNat hj (by decide))
        ((stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).1 _
          (stk_in hsz (a := a) (la := la) (b := 552) (lb := 560) h2 (by decide) (by omega) (by omega) hf))
  obtain ⟨hfA, -, hnwA⟩ := stkFrame hst (o := 416) (len := 8) (by decide) (by decide)
  obtain ⟨hfE, -, hnwE⟩ := stkFrame hst (o := 408) (len := 16) (by decide) (by decide)
  obtain ⟨hfV, -, hnwV⟩ := stkFrame hst (o := 352) (len := 8) (by decide) (by decide)
  have hmRh : Mapped s6.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 :=
    mp_tr f.handle (by decide) hR6
  have hmR6 : Sym.AllOf (fun x : BitVec 64 × Nat ↦ Mapped s6.data.dmem x.1 x.2 ∧ NoWrap x.1 x.2)
      (Once.cRegions (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
        (wp + BitVec.ofNat 64 (workerBytes * num + workerThread))) :=
    ⟨⟨hmK6, hnwK⟩, ⟨ha6.1, hnwA⟩, ⟨hmE6, hnwE⟩, ⟨hslot6.1, hnwV⟩, ⟨hmRh, hrnw⟩, trivial⟩
  have hpw : (Once.cRegions (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread))).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
    refine List.pairwise_cons.2 ⟨fun y hy ↦ ?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
      List.pairwise_cons.2 ⟨fun y hy ↦ ?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
        List.pairwise_cons.2 ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩⟩⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    · rcases hy with rfl | rfl | rfl | rfl
      exacts [stk_apart hsz (a := 552) (la := 16) (b := 416) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        stk_apart hsz (a := 552) (la := 16) (b := 408) (lb := 16) (by decide) (by decide) (.inl (by decide)),
        stk_apart hsz (a := 552) (la := 16) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        hsA 552 16 (by decide) (by decide) (by decide)]
    · rcases hy with rfl | rfl | rfl
      exacts [stk_apart hsz (a := 416) (la := 8) (b := 408) (lb := 16) (by decide) (by decide) (.inl (by decide)),
        stk_apart hsz (a := 416) (la := 8) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        hsA 416 8 (by decide) (by decide) (by decide)]
    · rcases hy with rfl | rfl
      exacts [stk_apart hsz (a := 408) (la := 16) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        hsA 408 16 (by decide) (by decide) (by decide)]
    · subst hy
      exact hsA 352 8 (by decide) (by decide) (by decide)
  have hvs : sp - 352#64 ≠ 0 := fun h ↦ by
    have := hsz
    bv_omega
  have hval : wordOf s6.data.dmem (sp - 352#64) 8 ≠ 0 := by
    rw [hslot6.2]
    intro h
    exact htp0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hdi6 : reg s6.data .rdi = sp - 416#64 := by
    rw [hregs6 .rdi (by decide), hrdi5, hf24_4, frW_all hm31, hf24, hrsi]
  have hCs : ∀ q, Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) q → StackReg rt sp q ∨ RecW wp num q := by
    intro q h
    obtain ⟨x, hx, hq⟩ := h
    simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [.inl (hfK q hq), .inl (hfA q hq), .inl (hfE q hq), .inl (hfV q hq), .inr (.inl hq)]
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown
      (fun q h ↦ (hCs q h).elim .inl fun h ↦ .inr (.inl h)) hCs
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.cWalk_run hkc (hpc6.trans (hkc.label (j := 0) rfl)) (by rw [hrsp6]; bv_omega) hdi6 hmR6 hpw ha6 he06
        (by rw [show sp - 408#64 + 8#64 = sp - 400#64 by bv_omega]; exact he86) hvs hval) hp6 hm6M hc6 with
    hrun | ⟨m7, s7, hm7, hm7M, ⟨⟨hpc7, hrsp7, hh7, hvs7, -, hrbx7, hrbp7, -, -, -, -, hdf7, hmc7⟩, hso7⟩, hp7, hc7,
      hd7⟩
  · exact .inl hrun
  -- 77: back from the closure, the state COMPLETE
  have hnCO : ∀ q, InRange (sp - 536#64) 112 q → ¬ Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64)
      (sp - 352#64) (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) q := fun q hq h ↦ by
    obtain ⟨x, hx, hxq⟩ := h
    simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact stk_off hsz (a := 536) (la := 112) (b := 552) (lb := 16) (by decide) (by decide) (.inr (by decide))
        hq hxq
    · exact stk_off hsz (a := 536) (la := 112) (b := 416) (lb := 8) (by decide) (by decide) (.inl (by decide))
        hq hxq
    · exact stk_off hsz (a := 536) (la := 112) (b := 408) (lb := 16) (by decide) (by decide) (.inl (by decide))
        hq hxq
    · exact stk_off hsz (a := 536) (la := 112) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide))
        hq hxq
    · exact hroff q hxq (hfO q hq)
  have hO7 : ∀ q, InRange (sp - 536#64) 112 q → s7.data.dmem.get? q = s5.data.dmem.get? q := fun q hq ↦
    (hso7 q (hnCO q hq)).trans (hfk6 q hq)
  have hW7 : ∀ q, InRange (onceAddr wp num) 4 q → s7.data.dmem.get? q = s5.data.dmem.get? q := fun q hq ↦ by
    refine (hso7 q fun h ↦ ?_).trans (hso6 q fun hx ↦ hoff q hq (hfC q hx))
    obtain ⟨x, hx, hxq⟩ := h
    simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [hoff q hq (hfK q hxq), hoff q hq (hfA q hxq), hoff q hq (hfE q hxq), hoff q hq (hfV q hxq),
      once_not_rec hrn hq hxq]
  have hmr6 : Mapped s6.data.dmem (rspOf s6.data) 8 := by
    rw [hrsp6]
    exact fun j hj ↦ hmC6 j (by omega)
  have hpc7' : s7.pc = Host.addrOf (ko + 77) := by
    rw [hpc7, show sp - 552#64 + 8#64 = rspOf s6.data by rw [hrsp6]; bv_omega,
      pc_ret (d := s6.data.dmem) hmr6 (fun _ _ ↦ rfl), hret6]
  have hat7 : Once.OAt ko (sp - 536#64) (onceAddr wp num) 77 s7 :=
    ⟨hpc7', by rw [hrsp7]; bv_omega, hrbp7.trans ((hregs6 .rbp (by decide)).trans hat5.rbp),
      hrbx7.trans ((hregs6 .rbx (by decide)).trans hat5.rbx), mp_tr hat5.mapped (by decide) hO7,
      mp_tr hat5.once (by decide) hW7⟩
  have h0 : wordOf s7.data.dmem (sp - 536#64 + 32#64) 4 = 0 :=
    (wa_tr hst5 (by decide) fun q hq ↦ hO7 q (in_sub hq (by decide) (by decide))).2
  have h1 : wordOf s7.data.dmem (onceAddr wp num) 4 = 1 := (wa_tr hone5 (by decide) hW7).2
  rcases sr_upto hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown (Rd := Once.OIn (sp - 536#64) (onceAddr wp num))
      (Wr := Once.OIn (sp - 536#64) (onceAddr wp num)) (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) hOs
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oAfter_run hko hnwO hwn hapOW hat7 h0 h1) hp7 hm7M hc7 with
    hrun | ⟨m8, s8, hm8, hm8M, ⟨⟨hret8, hz8, hdf8, hfr8⟩, hso8⟩, hp8, hc8, hd8⟩
  · exact .inl hrun
  -- 95: the return into `initialize`
  rcases fr_upto hsys hsp hlib hy hG hcnt hown (fun q h ↦ hFW q h.wr) hstk hap hfO (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (oRet95_run hko hnwO hret8.pc hret8.rsp hret8.mapped)) hp8 hm8M hc8 (hKi := KeptIn.a) with
    hrun | ⟨m9, s9, hm9, hm9M, ⟨⟨hpc9, hrsp9, hregs9, hdf9, hmf9⟩, hso9⟩, hp9, hc9, hd9⟩
  · exact .inl hrun
  have hfr : Once.frW s8.data.dmem (sp - 536#64) 104 = Once.frW s.data.dmem (sp - 536#64) 104 := by
    rw [hfr8, frW_tr (d := s5.data.dmem) (fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hat5.mapped (104 + j) (by omega))
      (fun q hq ↦ hO7 q (in_sub hq (by decide) (by decide))), hfr5, hfr4, frW_all hm31, hfr1]
  have hmr : Mapped s.data.dmem (rspOf s.data) 8 := by
    rw [he.rsp]
    exact fun j hj ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he.mapped (104 + j) (by omega)
  have hpc9' : s9.pc = Host.addrOf (ki + 17) := by
    have h := pc_ret (d := s.data.dmem) hmr (fun _ _ ↦ rfl)
    rw [he.rsp, hret] at h
    rw [hpc9]
    have h' := congrArg Int64.ofBitVec hfr
    unfold Once.frW at h'
    exact h'.trans h
  have hsv7 : Once.OSaved s7.data.dmem (sp - 536#64) s.data := osaved_tr hsv5 hat5.mapped hO7
  -- the memory from `s` to `s9`
  have hso : SameOutside s.data.dmem s9.data.dmem
      (fun q ↦ InRange (sp - 552#64) 160 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) := fun q hq ↦ by
    have hq1 : ¬ InRange (sp - 552#64) 160 q := fun h ↦ hq (.inl h)
    have hq2 : ¬ InRange (sp - 352#64) 8 q := fun h ↦ hq (.inr (.inl h))
    have hq3 : ¬ RecW wp num q := fun h ↦ hq (.inr (.inr h))
    have hfq : ¬ InRange (sp - 536#64) 112 q := fun h ↦ hq1 (stk_in hsz (a := 536) (la := 112) (b := 552)
      (lb := 160) (by decide) (by decide) (by decide) (by decide) h)
    have nO : ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun h ↦ by
      rcases h with h | h
      exacts [hfq h, hq3 (.inr h)]
    have nC : ¬ Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
        (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) q := fun h ↦ by
      obtain ⟨x, hx, hxq⟩ := h
      simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hq1 (stk_in hsz (a := 552) (la := 16) (b := 552) (lb := 160) (by decide) (by decide) (by decide)
          (by decide) hxq)
      · exact hq1 (stk_in hsz (a := 416) (la := 8) (b := 552) (lb := 160) (by decide) (by decide) (by decide)
          (by decide) hxq)
      · exact hq1 (stk_in hsz (a := 408) (la := 16) (b := 552) (lb := 160) (by decide) (by decide) (by decide)
          (by decide) hxq)
      · exact hq2 hxq
      · exact hq3 (.inl hxq)
    rw [hso9 q hfq, hso8 q nO, hso7 q nC, hso6 q fun h ↦ hq1 (stk_in hsz (a := 544) (la := 120) (b := 552)
      (lb := 160) (by decide) (by decide) (by decide) (by decide) h), hm5 q nO]
  have hmI9 : Mapped s9.data.dmem (sp - 424#64) 48 := fun j hj ↦ by
    have hq : InRange (sp - 424#64) 48 (sp - 424#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat hj (by decide)
    rw [hso9 _ (stk_off hsz (a := 424) (la := 48) (b := 536) (lb := 112) (by decide) (by decide) (.inr (by decide))
      hq), hso8 _ (hnO 424 48 (by decide) (by decide) (.inr (by decide)) _ hq)]
    by_cases hcq : Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
        (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) (sp - 424#64 + BitVec.ofNat 64 j)
    · obtain ⟨x, hx, hxq⟩ := hcq
      obtain ⟨he', hlt⟩ := LibcWitness.eq_add_of_inRange hxq
      rw [he']
      exact hmc7 x hx _ hlt
    · rw [hso7 _ hcq, hI6 _ hq]
      exact hmI j hj
  have hmF9 : Mapped s9.data.dmem (sp - 552#64) 128 := fun j hj ↦ by
    by_cases h : j < 16
    · have hq : InRange (sp - 552#64) 16 (sp - 552#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat h (by decide)
      rw [hso9 _ (stk_off hsz (a := 552) (la := 16) (b := 536) (lb := 112) (by decide) (by decide)
        (.inl (by decide)) hq), hso8 _ (hnO 552 16 (by decide) (by decide) (.inl (by decide)) _ hq)]
      exact hmc7 _ List.mem_cons_self j h
    · have h' := hmf9 (j - 16) (by omega)
      rwa [show sp - 536#64 + BitVec.ofNat 64 (j - 16) = sp - 552#64 + BitVec.ofNat 64 j by bv_omega] at h'
  refine .inr ⟨m9, s9, by omega, hm9M, hp9, hc9,
    fun h ↦ hd9 (hd8 (hd7 (hd6 (hd5 (hd4 (hd3 (hd2 (hd1 h)))))))), hpc9', by rw [hrsp9]; bv_omega,
    (hregs9 .r13 (by decide)).trans (hret8.r13.trans hsv7.r13),
    (hregs9 .r14 (by decide)).trans (hret8.r14.trans hsv7.r14),
    (hregs9 .r15 (by decide)).trans (hret8.r15.trans hsv7.r15),
    hdf9.trans (hdf8.trans (hdf7.trans (hdf6.trans (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans hdf1))))))),
    wa_off hso9 (by decide) (fun q hq hx ↦ hoff q hq (hfO q hx)) hz8,
    wa_off hso9 (by decide) (fun q hq hx ↦ hroff q hq (hfO q hx))
      (wa_off hso8 (by decide) (fun q hq hx ↦ hrO q hq hx) (by rw [← hslot6.2]; exact hh7)),
    wa_off hso9 (by decide) (fun q hq hx ↦ stk_off hsz (a := 352) (la := 8) (b := 536) (lb := 112) (by decide)
        (by decide) (.inr (by decide)) hq hx)
      (wa_off hso8 (by decide) (fun q hq hx ↦ hnO 352 8 (by decide) (by decide) (.inr (by decide)) q hq hx) hvs7),
    hmI9, hmF9, hso⟩

omit hwa hFW in
/-- **`initialize` after `Once::call` (17) to its return (251)**: the epilogue and the return to the address at
`sp - 384`; no register but RSP changed, no byte outside `initialize`'s frame. -/
theorem init_out (hFWO : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F q) {kl ki : Nat}
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki) {d : DataMem}
    (hst : StartStack d rt sp) {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (hpc : s.pc = Host.addrOf (ki + 17)) (hrsp : rspOf s.data = sp - 424#64)
    (hmI : Mapped s.data.dmem (sp - 424#64) 48) {x : Nat} (hx : WordAt s.data.dmem (sp - 384#64) 8 x)
    (hxr : Int64.ofBitVec (BitVec.ofNat 64 x) = Host.addrOf (kl + 251)) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        s'.pc = Host.addrOf (kl + 251) ∧ rspOf s'.data = sp - 376#64 ∧
        (∀ g, g ≠ .rsp → reg s'.data g = reg s.data g) ∧ s'.data.df = s.data.df ∧
        Mapped s'.data.dmem (sp - 424#64) 48 ∧
        SameOutside s.data.dmem s'.data.dmem (InRange (sp - 424#64) 48) := by
  obtain ⟨hfI, -, hnwI⟩ := stkFrame hst (o := 424) (len := 48) (by decide) (by decide)
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFWO hstk hap hfI (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (iRet_run hki hnwI hpc hrsp hmI)) hp hmM hc (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hpc1, hrsp1, hregs1, hdf1, hmI1, hfk1⟩, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hmem1 : ∀ q, s1.data.dmem.get? q = s.data.dmem.get? q := fun q ↦ by
    by_cases h : InRange (sp - 424#64) 48 q
    · exact hfk1 q (by rw [BitVec.add_zero]; exact h)
    · exact hso1 q h
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFWO hstk hap hfI (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (iRet18_run hki hnwI hpc1 hrsp1 hmI1)) hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hpc2, hrsp2, hregs2, hdf2, hmI2⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have hw : wordOf s1.data.dmem (sp - 424#64 + BitVec.ofNat 64 40) 8 = x := by
    rw [sp_add (a := 424) (o := 40) (c := 384) rfl (by decide), wordOf_all hmem1, hx.2]
  refine .inr ⟨m2, s2, by omega, hm2M, hp2, hc2, fun h ↦ hd2 (hd1 h), by rw [hpc2, hw, hxr],
    by rw [hrsp2]; bv_omega, fun g hg ↦ (hregs2 g hg).trans (hregs1 g hg), hdf2.trans hdf1, hmI2,
    fun q hq ↦ (hso2 q hq).trans (hmem1 q)⟩

/-- **The loop head's call of `OnceLock::initialize` (250) to its return (251)** (`init_in`, `once_body`,
`init_out`): the record's `Once` word COMPLETE `0`, its handle word the handle, the loop frame's slot at 24 `0`
(the reference moved into the record); R13 to R15 kept; no byte changed outside the frames below the loop head's,
the slot and the record's words; or the start runs at `M`. -/
theorem hd_init {kl ki ko kc : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc) (htls : StartTlsIn L i (L.tb i))
    (hrn : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12)
    (hgn : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hvn : NoWrap (addrOf handleVtableLabel + 32#64) 8) (htp0 : tp ≠ 0)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (hat : HAt kl (sp - 376#64) p 250 s) (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem)
    (hrdi : reg s.data .rdi = wp + BitVec.ofNat 64 num * 24#64)
    (hrsi : reg s.data .rsi = sp - 376#64 + BitVec.ofNat 64 24)
    (honce : WordAt s.data.dmem (onceAddr wp num) 4 3)
    (hslot : WordAt s.data.dmem (sp - 376#64 + BitVec.ofNat 64 24) 8 tp.toNat) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 251 s' ∧ LhF rt sp (L.tb i) tp p wp num s'.data.dmem ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 0 ∧
        WordAt s'.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat ∧
        WordAt s'.data.dmem (sp - 376#64 + BitVec.ofNat 64 24) 8 0 ∧
        reg s'.data .r13 = reg s.data .r13 ∧ reg s'.data .r14 = reg s.data .r14 ∧
        reg s'.data .r15 = reg s.data .r15 ∧ s'.data.df = s.data.df ∧
        SameOutside s.data.dmem s'.data.dmem
          (fun q ↦ InRange (sp - 552#64) 176 q ∨ InRange (sp - 376#64 + BitVec.ofNat 64 24) 8 q ∨ RecW wp num q) := by
  have e24 : sp - 376#64 + BitVec.ofNat 64 24 = sp - 352#64 := sp_add rfl (by decide)
  rw [e24] at hrsi hslot ⊢
  have hst := f.stack
  have hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64 := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).2.2
  have hS := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).1
  have hoff : ∀ q, InRange (onceAddr wp num) 4 q → ¬ StackReg rt sp q := fun q hq ↦ hap q (ko_once hq).2
  have hroff : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q → ¬ StackReg rt sp q :=
    fun q hq ↦ hap q (ko_rec hq).2
  have hrecS : ∀ q, RecW wp num q → ¬ StackReg rt sp q := fun q h ↦ h.elim (hroff q) (hoff q)
  have hsub : ∀ a la, la ≤ a → a ≤ 552 → ∀ q, InRange (sp - BitVec.ofNat 64 a) la q → StackReg rt sp q :=
    fun a la h1 h2 q hq ↦ hS q (stk_in hsz (a := a) (la := la) (b := 552) (lb := 560) h2 (by decide) (by omega)
      (by omega) hq)
  -- 250 → `Once::call`'s entry
  rcases init_in hsys hsp hlib hy hstk hap hwa hG hcnt hown (fun q h ↦ hFW q h.wr) hkl hki hko hrn hmM hp hat hst
      hrdi hrsi honce hc with
    hrun | ⟨m1, s1, hm1, hm1M, hp1, hc1, hd1, he1, hret1, hrsi1, hrdx1, hregs1, hdf1, ha1, he01, he81, honce1,
      ⟨x, hx1, hxr⟩, hmI1, hso1⟩
  · exact .inl hrun
  have hX1 : ∀ q, (InRange (sp - 432#64) 56 q ∨ InRange (onceAddr wp num) 4 q) →
      StackReg rt sp q ∨ RecW wp num q ∨ IdW (L.tb i) q ∨ InRange tp 8 q := fun q h ↦
    h.elim (fun h ↦ .inl (hsub 432 56 (by decide) (by decide) q h)) fun h ↦ .inr (.inl (.inr h))
  have f1 := f.off hstk htls hwa hap hX1 (fun q _ hx ↦ hso1 q hx)
    (fun q h ↦ by
      rcases h with h | h
      · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
        rw [he]
        by_cases h8 : (q - (sp - 432#64)).toNat < 8
        · have h' := he1.mapped ((q - (sp - 432#64)).toNat + 104) (by omega)
          rwa [show sp - 536#64 + BitVec.ofNat 64 ((q - (sp - 432#64)).toNat + 104) =
            sp - 432#64 + BitVec.ofNat 64 (q - (sp - 432#64)).toNat by bv_omega] at h'
        · have h' := hmI1 ((q - (sp - 432#64)).toNat - 8) (by omega)
          rwa [show sp - 424#64 + BitVec.ofNat 64 ((q - (sp - 432#64)).toNat - 8) =
            sp - 432#64 + BitVec.ofNat 64 (q - (sp - 432#64)).toNat by bv_omega] at h'
      · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
        rw [he]
        exact he1.once _ hlt)
    (mp_tr f.cnt (by decide) fun q hq ↦ hso1 q fun h ↦ h.elim
      (fun h ↦ hap q (off_tp (in_wide hq (by decide))) (hsub 432 56 (by decide) (by decide) q h))
      fun h ↦ rec_tp hwa q (.inr h) (in_wide hq (by decide)))
  have hslot1 := wa_off hso1 (by decide) (fun q hq hx ↦ hx.elim
    (stk_off hsz (a := 352) (la := 8) (b := 432) (lb := 56) (by decide) (by decide) (.inr (by decide)) hq)
    fun h ↦ hoff q h (hsub 352 8 (by decide) (by decide) q hq)) hslot
  -- `Once::call`
  rcases once_body hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown hko hkc hrn hgn hvn htp0 hm1M hp1 he1 hret1
      hrsi1 hrdx1 f1 ha1 he01 he81 honce1 hslot1 hmI1 hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, hp2, hc2, hd2, hpc2, hrsp2, hr13_2, hr14_2, hr15_2, hdf2, hz2, hh2, hv2, hmI2, hmF2,
      hso2⟩
  · exact .inl hrun
  have hx2 := wa_off hso2 (by decide) (fun q hq hx ↦ by
    rcases hx with hx | hx | hx
    · exact stk_off hsz (a := 384) (la := 8) (b := 552) (lb := 160) (by decide) (by decide) (.inr (by decide)) hq hx
    · exact stk_off hsz (a := 384) (la := 8) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)) hq hx
    · exact hrecS q hx (hsub 384 8 (by decide) (by decide) q hq)) hx1
  -- back in `initialize`, to 251
  rcases init_out hsys hsp hlib hy hstk hap hG hcnt hown (fun q h ↦ hFW q h.wr) (kl := kl) hki hst hm2M hp2 hpc2
      hrsp2 hmI2 hx2 hxr
      hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, hp3, hc3, hd3, hpc3, hrsp3, hregs3, hdf3, hmI3, hso3⟩
  · exact .inl hrun
  -- the memory from `s` to `s3`
  have hnI : ∀ q, ¬ InRange (sp - 552#64) 176 q → ¬ InRange (sp - 424#64) 48 q := fun q h hq ↦
    h (stk_in hsz (a := 424) (la := 48) (b := 552) (lb := 176) (by decide) (by decide) (by decide) (by decide) hq)
  have hso : SameOutside s.data.dmem s3.data.dmem
      (fun q ↦ InRange (sp - 552#64) 176 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) := fun q hq ↦ by
    have hq1 : ¬ InRange (sp - 552#64) 176 q := fun h ↦ hq (.inl h)
    rw [hso3 q (hnI q hq1), hso2 q fun h ↦ by
        rcases h with h | h | h
        · exact hq1 (stk_in hsz (a := 552) (la := 160) (b := 552) (lb := 176) (by decide) (by decide) (by decide)
            (by decide) h)
        · exact hq (.inr (.inl h))
        · exact hq (.inr (.inr h)),
      hso1 q fun h ↦ by
        rcases h with h | h
        · exact hq1 (stk_in hsz (a := 432) (la := 56) (b := 552) (lb := 176) (by decide) (by decide) (by decide)
            (by decide) h)
        · exact hq (.inr (.inr (.inr h)))]
  have hR3 : ∀ q, RecW wp num q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q h ↦
    hso3 q fun hx ↦ hrecS q h (hsub 424 48 (by decide) (by decide) q hx)
  have hV3 : ∀ q, InRange (sp - 352#64) 8 q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q h ↦
    hso3 q (stk_off hsz (a := 352) (la := 8) (b := 424) (lb := 48) (by decide) (by decide) (.inr (by decide)) h)
  have hz3 := wa_tr hz2 (by decide) fun q hq ↦ hR3 q (.inr hq)
  have hh3 := wa_tr hh2 (by decide) fun q hq ↦ hR3 q (.inl hq)
  have hv3 := wa_tr hv2 (by decide) hV3
  have hmX : ∀ q, (InRange (sp - 552#64) 176 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) →
      (s3.data.dmem.get? q).isSome := fun q h ↦ by
    rcases h with h | h | h | h
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      by_cases h8 : (q - (sp - 552#64)).toNat < 128
      · rw [hso3 _ (stk_off hsz (a := 552) (la := 128) (b := 424) (lb := 48) (by decide) (by decide)
          (.inl (by decide)) (LibcWitness.inRange_ofNat h8 (by decide)))]
        exact hmF2 _ h8
      · have h' := hmI3 ((q - (sp - 552#64)).toNat - 128) (by omega)
        rwa [show sp - 424#64 + BitVec.ofNat 64 ((q - (sp - 552#64)).toNat - 128) =
          sp - 552#64 + BitVec.ofNat 64 (q - (sp - 552#64)).toNat by bv_omega] at h'
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      exact hv3.1 _ hlt
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      exact hh3.1 _ hlt
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      exact hz3.1 _ hlt
  have hX : ∀ q, (InRange (sp - 552#64) 176 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) →
      StackReg rt sp q ∨ RecW wp num q ∨ IdW (L.tb i) q ∨ InRange tp 8 q := fun q h ↦ by
    rcases h with h | h | h
    · exact .inl (hsub 552 176 (by decide) (by decide) q h)
    · exact .inl (hsub 352 8 (by decide) (by decide) q h)
    · exact .inr (.inl h)
  have f3 := f.off hstk htls hwa hap hX (fun q _ hx ↦ hso q hx) hmX
    (mp_tr f.cnt (by decide) fun q hq ↦ hso q fun h ↦ by
      rcases h with h | h | h
      · exact hap q (off_tp (in_wide hq (by decide))) (hsub 552 176 (by decide) (by decide) q h)
      · exact hap q (off_tp (in_wide hq (by decide))) (hsub 352 8 (by decide) (by decide) q h)
      · exact rec_tp hwa q h (in_wide hq (by decide)))
  have hmL3 : Mapped s3.data.dmem (sp - 376#64) 128 := fun j hj ↦ by
    have hq : InRange (sp - 376#64) 128 (sp - 376#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat hj (by decide)
    by_cases hv : InRange (sp - 352#64) 8 (sp - 376#64 + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hv
      rw [he]
      exact hv3.1 _ hlt
    · rw [hso _ fun h ↦ by
        rcases h with h | h | h
        · exact stk_off hsz (a := 376) (la := 128) (b := 552) (lb := 176) (by decide) (by decide)
            (.inr (by decide)) hq h
        · exact hv h
        · exact hrecS _ h (hsub 376 128 (by decide) (by decide) _ hq)]
      exact hat.mapped j hj
  refine .inr ⟨m3, s3, by omega, hm3M, hp3, hc3, fun h ↦ hd3 (hd2 (hd1 h)),
    ⟨hpc3, hrsp3, (hregs3 .r14 (by decide)).trans (hr14_2.trans ((hregs1 .r14 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hat.r14)), hmL3⟩, f3, hz3, hh3, hv3,
    (hregs3 .r13 (by decide)).trans (hr13_2.trans (hregs1 .r13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))),
    (hregs3 .r14 (by decide)).trans (hr14_2.trans (hregs1 .r14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))),
    (hregs3 .r15 (by decide)).trans (hr15_2.trans (hregs1 .r15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))),
    hdf3.trans (hdf2.trans hdf1), hso⟩

end

end ProverAsm.Threads.Start
