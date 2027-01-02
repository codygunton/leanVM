import ProverX64V3Clmul.Runtime.Threads.Start.Safe
import ProverX64V3Clmul.Runtime.Threads.Start.Switch
import ProverX64V3Clmul.Runtime.Threads.Start.Stage0
import ProverX64V3Clmul.Runtime.Threads.Start.Stage1
import ProverX64V3Clmul.Runtime.Threads.Start.Stage2
import ProverX64V3Clmul.Runtime.Threads.Start.Stage3
import ProverX64V3Clmul.Runtime.Threads.Start.Stage4
import ProverX64V3Clmul.Runtime.Threads.Start.Stage5
import ProverX64V3Clmul.Runtime.Threads.Start.Stage6
import ProverX64V3Clmul.Runtime.Threads.Start.Stage7
import ProverX64V3Clmul.Runtime.Threads.Start.Stage8
import ProverX64V3Clmul.Runtime.Threads.Start.Stage10
import ProverX64V3Clmul.Runtime.Threads.Start.Stage11
import ProverX64V3Clmul.Runtime.Threads.Start.Stage12
import ProverX64V3Clmul.Runtime.Threads.Start.Stage13
import ProverX64V3Clmul.Runtime.Threads.Start.Stage14
import ProverX64V3Clmul.Runtime.Threads.Start.Stage15
import ProverX64V3Clmul.Runtime.Threads.Start.Stage16
import ProverX64V3Clmul.Runtime.Threads.Start.Stage17
import ProverX64V3Clmul.Runtime.Threads.Start.Stage18
import ProverX64V3Clmul.Runtime.Threads.Start.Stage19
import ProverX64V3Clmul.Runtime.Threads.Start.Stage20
import ProverX64V3Clmul.Runtime.Threads.Start.Stage21
import ProverX64V3Clmul.Runtime.Threads.Start.Stage22
import ProverX64V3Clmul.Runtime.Threads.Start.Stage23Adv

/-!
# A thread's start is safe (threads, a thread's start)

`start_safe`: `StartSafe`'s conclusion from its premises, its library contracts at `L.errnoOff` (`LibContracts`, of
`StartSafe`'s `LibModel`, condition C1), and the start's internal premises (`Start/Hyps.lean`: the library in order on
`Lg`, `pthread_create` at none of the start's entries, `DtorsOthers`, `KeysHeld`, `StackGotApart`, `BoxOthers`,
`StartNoRead`; `CxaThreadAtexitLinked`; the start's functions placed in the image, `register`'s followed by an
instruction), each discharged at the pool's setup. The library's places are off the start's code by the library's
text (`TextOk`, of `LibContracts`; `Start/TextOff.lean`). Every stage advances (`Stage0` to `Stage23Adv`), within
its rely (`startRs`: `boxRel box R` up to the box's `free`, stage `15`, then `R`), carrying the library's state
(`StageLib`: `DTORS`' key up to `lazy_init`'s install, the box's block up to its `free`; the stages' own calls keep
them by their contracts, the others by `DtorsOthers` and `BoxOthers`), so `startSafeAt_of` gives `StartSafeAt`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- **The stages' relies**: `boxRel box R` up to the box's `free` (stage `15`), `R` after it. -/
def startRs (box : BitVec 64) (R : DataMem → DataMem → Prop) (j : Nat) : DataMem → DataMem → Prop :=
  if j ≤ 15 then boxRel box R else R

theorem startRs_pre {box : BitVec 64} {R : DataMem → DataMem → Prop} {j : Nat} (hj : j ≤ 15) :
    startRs box R j = boxRel box R := by
  simp [startRs, hj]

theorem startRs_post {box : BitVec 64} {R : DataMem → DataMem → Prop} {j : Nat} (hj : 16 ≤ j) :
    startRs box R j = R := by
  simp [startRs, show ¬ j ≤ 15 by omega]

section
variable {L M B G : Type} {A : Arch L M B G}

/-- Every state of a run is reached from its first. -/
theorem reach_run (r : Run A) : ∀ n, Reach A (r.s 0) (r.s n)
  | 0 => .refl _
  | n + 1 => by
    rcases r.next n with h | h | ⟨-, -, h⟩
    · exact .tail _ (reach_run r n) h
    · exact .flush _ (reach_run r n) h
    · rw [h]; exact reach_run r n

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {F Rd : BitVec 64 → Prop} {r : Run (arch lib Call Spawn)} {i n : Nat}
  {tb : BitVec 64} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}

/-- A stage before the free, within `boxRel box R`, among `startRs`, carrying the library's state. -/
theorem adv_pre {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} {j : Nat} (hj : j ≤ 14)
    (h : AdvanceL r i n tb F Rd (fun _ ↦ boxRel box R) rt sp box tp dp p wp np x0 num nl o K B M j) :
    AdvanceL r i n tb F Rd (startRs box R) rt sp box tp dp p wp np x0 num nl o K B M j :=
  h.rel (startRs_pre (by omega)) fun j' _ d d' hd ↦ by
    unfold startRs
    split
    · exact hd
    · exact hd.1

/-- A stage after the free, within `R`, among `startRs`. -/
theorem adv_post {j : Nat} (hj : 16 ≤ j)
    (h : Advance r i n tb F Rd (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o M j) :
    Advance r i n tb F Rd (startRs box R) rt sp box tp dp p wp np x0 num nl o M j :=
  h.rel (startRs_post hj) fun j' hj' d d' hd ↦ by rw [startRs_post (by omega)]; exact hd

/-- No stage from `startStages` on. -/
theorem adv_none {Rs : Nat → DataMem → DataMem → Prop} {j : Nat} (hj : startStages ≤ j) :
    Advance r i n tb F Rd Rs rt sp box tp dp p wp np x0 num nl o M j :=
  fun _ _ _ _ hs ↦ absurd hs.lt (by omega)

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

omit [Host] in
/-- The start's thread-local labels end in `@DTPOFF`, as lists of characters. -/
theorem startTls_suffix : ∀ w ∈ startTlsWords, "@DTPOFF".toList <:+ w.1.toList := by
  decide +kernel

/-- **The start's thread-locals are in the thread's block** (`StartTlsIn`), from `ThreadsAt`'s `TlsIn` and the labels'
`StartTlsFit`: each word lies between its place and the block pointer. -/
theorem startTlsIn_of {L : PoolLayout} {i : Nat} (hT : TlsIn L) (hi : i < L.T) (hf : StartTlsFit) :
    StartTlsIn L i (L.tb i) := by
  intro w hw q hq
  obtain ⟨a, ha, hle⟩ := hf w hw
  have hl : w.1.endsWith "@DTPOFF" = true := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff, String.copy_toSlice]
    exact startTls_suffix w hw
  refine hT i hi w.1 a hl ha q ?_
  have e : addrOf w.1 = a.toBitVec := by
    show (Kraken.label! w.1).toBitVec = _
    rw [Kraken.Labels.label!_of_label? ha]
  simp only [blockOf, e, InRange] at hq ⊢
  omega

/-- **The box is live at the stages up to its `free`** (`BoxLive`): `thread_start`'s entry, its directives before 67,
and `free`'s entry, RSP in the 160 bytes below `sp` (`free_rsp`), no place of the start's code there (the library's
text). -/
theorem StartAt.boxLive (hlib : TextOk lib) (hR : RegTail lib) (hfree : lib (Kraken.label! glibcAlloc.free))
    {rt : Runtime} {sp tb box tp dp p wp np : BitVec 64} {num nl c j : Nat} {st : MachineState} {d : DataMem}
    (h : StartAt rt sp tb box tp dp p wp np num nl c j st d) (hj : j ≤ 15) : BoxLive sp st := by
  cases h with
  | @entry _ _ _ pc => exact .inl pc
  | @atFree _ _ _ _ common pc _ rsp =>
    exact .inr (.inr (.inr ⟨.inl fun hc ↦ not_lib_codePc hlib hR hc (pc ▸ hfree),
      (free_rsp common.stack rsp).2.2.2.2⟩))
  | _ =>
    first
    | omega
    | (refine .inr (.inl ⟨_, _, ‹Placed ProverX64V3Clmul.Runtime.ThreadStart.code _›, ?_, ‹_›⟩); decide)

/-- **The stages before the loop head's last (`0` to `22`) advance**, carrying the library's state, for any `F` off the
start's writes outside the record (`StartWrO`): none of them writes the record's 12 bytes, so they advance with the
record in `F` too (`Start/OnceMem.lean`). `start_safe` takes them with its `F`, and stage `23` (`adv_atHd12`) beside. -/
theorem stages_adv {rt : Runtime} {L : PoolLayout} {Lg : G → Prop} {R : DataMem → DataMem → Prop}
    {F : BitVec 64 → Prop} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib) (hR : RegTail lib) (hln : CxaThreadAtexitLinked)
    {kts kst klz ks kh kr kd kg kl : Nat}
    (hkts : Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts) (hkst : Placed tlsStubCode kst)
    (hklz : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    {r : Run (arch lib Call Spawn)} {i n M : Nat} {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat}
    {o : Nat → Nat}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hLB : StartLibs lib Call Spawn rt L.errnoOff B K (LgBox Call Lg box))
    (hLg : ∀ k, k ≤ M → Lg (r.s k).lib)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFWO : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb) (htbL : tb = L.tb i)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num)
    (hk : Lift.KeepOn r i F R n n M) (hox : o n ≤ x0) (hcnt : CountOn r i F tp o n M)
    (hbo : BoxOn r i F sp box n M) (hbl : BoxNotLib r i sp box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tb i) + L.errnoOff) 4 q → ¬ Call.own g q)
    (hdo : DtorsOthers r i F K n M) (hkeys : KeysHeld r i K n M) (hgot : StackGotApart rt sp)
    (hbx : BoxOthers r i F sp box B n M) (hnr : StartNoRead r i F L box n M) :
    ∀ j, j < 23 → AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (startRs box R) rt sp box tp dp p
      wp np x0 num nl o K B M j := by
  have hyB := hy.box
  have hGB := box_guard hk hLg hbo hbl
  have hIB := boxInv_ok hlib hR hL.freeLib sp
  have hIL : ∀ s, BoxInv sp s → BoxLive sp s := fun _ h ↦ h.1
  have hGA := Guard.of_all hk hLg
  intro j hj
  match j, hj with
  | 0, _ => exact adv_pre (by decide) (adv_entry hsys hspL hlib hkts hyB hFWO hstk htls hap hGB hIB hIL hcnt hown hdo
      hbx)
  | 1, _ => exact adv_pre (by decide) (adv_at8 hsys hspL hlib hyB hFWO hstk htls hap hca hwa hGB hIB hIL hcnt hown hox
      hx0 hdo hbx)
  | 2, _ => exact adv_pre (by decide) (adv_at14 hsys hspL hlib hLB hyB hFWO hstk htls hap hwa htbL hGB hIB hcnt hnr hown
      hstko hEo hkst hIL hdo hbx)
  | 3, _ => exact adv_pre (by decide) (adv_at15 hsys hspL hlib hyB hFWO hstk htls hap hca hwa hGB hIB hcnt hown hIL hdo
      hbx)
  | 4, _ => exact adv_pre (by decide) (adv_at85 hsys hspL hlib hyB hFWO htls hap hca hwa hGB hIB hcnt hown hIL hdo hbx)
  | 5, _ => exact adv_pre (by decide) (adv_at86 hsys hspL hlib hyB hstk htls hGB hIB hcnt hown hal hIL hdo hbx)
  | 6, _ => exact adv_pre (by decide) (adv_at87 hsys hspL hlib hLB hyB hFWO hstk htls hap hwa htbL hGB hIB hcnt hnr hown
      hstko hEo hIL hdo hbx)
  | 7, _ => exact adv_pre (by decide) (adv_at90 hsys hspL hlib hLB hyB hFWO hstk htls hap hwa htbL hGB hIB hcnt hnr hown
      hstko hEo hkeys hgot hal hklz hIL hdo hbx)
  | 8, _ => exact adv_pre (by decide) (adv_at30 hsys hspL hlib hyB hFWO hstk htls hap hGB hIB hcnt hown hIL hdo hbx)
  | 9, _ => exact adv_pre (by decide) (adv_at35 hsys hspL hlib hyB hFWO hstk htls hap hca hwa hGB hIB hcnt hown hIL hdo
      hbx)
  | 10, _ => exact adv_pre (by decide) (adv_at40 hsys hspL hlib hyB hFWO hstk htls hap hGB hIB hcnt hown hIL hdo hbx)
  | 11, _ => exact adv_pre (by decide) (adv_at49 hsys hspL hlib hLB hyB hFWO hstk htls hap hwa htbL hGB hIB hcnt hnr hown
      hstko hIL hdo hbx)
  | 12, _ => exact adv_pre (by decide) (adv_at53 hsys hspL hlib hLB hyB hFWO hstk htls hap hwa htbL hGB hIB hcnt hnr hown
      hstko hIL hdo hbx)
  | 13, _ => exact adv_pre (by decide) (adv_at56 hsys hspL hlib hLB hyB hFWO hstk htls hap hwa htbL hGB hIB hcnt hnr hown
      hstko hIL hdo hbx)
  | 14, _ => exact adv_pre (by decide) (adv_at58 hsys hspL hlib hyB hFWO hstk htls hap hca hwa htbL hGB hIB hcnt hown hIL
      hdo hbx)
  | 15, _ => exact (adv_atFree hsys hspL hlib hR hL hy hFWO hstk htls hap hba hwa htbL hk hLg hbo hbx hcnt hnr hown
      hstko (startRs_pre (by decide)) (startRs_post (by decide)))
  | 16, _ => exact (adv_post (by decide) (adv_at67 hsys hspL hlib hy hFWO hstk htls hap hwa htbL hGA hcnt hown
      hks)).toL (by decide)
  | 17, _ => exact (adv_post (by decide) (adv_atShim hsys hspL hlib hy hFWO hstk htls hap hwa htbL hGA hcnt
      hown)).toL (by decide)
  | 18, _ => exact (adv_post (by decide) (adv_atHooks hsys hspL hlib hL hy hFWO hstk htls hap hca hba hwa htbL hGA hcnt
      hnr hown hstko hEo hkh hkst)).toL (by decide)
  | 19, _ => exact (adv_post (by decide) (adv_atHkReg hsys hspL hlib hL hy hFWO hstk htls hap hba hwa htbL hGA hcnt hnr
      hown hstko hEo hln hkr)).toL (by decide)
  | 20, _ => exact (adv_post (by decide) (adv_atHk92 hsys hspL hlib hy hFWO hstk htls hap hca hwa htbL hGA hcnt hown
      hkd hkg)).toL (by decide)
  | 21, _ => exact (adv_post (by decide) (adv_atSh24 hsys hspL hlib hy hFWO hstk htls hap hwa htbL hGA hcnt hown
      hkl)).toL (by decide)
  | 22, _ => exact (adv_post (by decide) (adv_atHd11 hsys hspL hlib hL hy hFWO hstk htls hap hba hwa htbL hGA hcnt hnr
      hown hstko hEo hkst)).toL (by decide)
  | j + 23, hj => omega

/-- **A thread's start is safe** (`StartSafe`'s conclusion, `start_safe`): for the library's contracts at the layout's
`errno` offset (`LibContracts … L.errnoOff B K`, `StartSafe`'s `LibModel`) and the start's internal premises, thread
`i`, standing at `n` at a place of its start with `StartSafe`'s premises, is at `StartSafeAt` at `M`: it runs there
from a place of its start, or its start ended by `M` (`StartEnd`). -/
theorem start_safe {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop}
    -- the start's internal premises about the library and the image
    (hok : ∀ g, Lg g → Call.ok g)
    (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hspO : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
      ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free)
    (hln : CxaThreadAtexitLinked)
    {kts kst klz ks kh kr kd kg kl ki ko kc : Nat}
    (hkts : Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts) (hkst : Placed tlsStubCode kst)
    (hklz : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hkrT : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length)))
    -- `StartSafe`'s premises, its `LibModel` at `B` and `K`
    (hTh : ThreadsAt lib Call Spawn L S0) (hC : LibContracts rt Call lib L.errnoOff B K)
    (hO : OwnApart Call (ThreadsOwn L))
    (r : Run (arch lib Call Spawn)) (hr0 : r.s 0 = S0)
    {i n M : Nat} {t0 : Thr MachineState} {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat}
    (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) (hnM : n ≤ M)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (ht0 : (r.s n).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : StartStackIn L i rt sp) (hfit : StartTlsFit)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : StartMid rt sp t0.tb box tp dp p wp np num nl (o n) (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i))
    (hk : Lift.KeepOn r i F R n n M) (hox : o n ≤ x0) (hcnt : CountOn r i F tp o n M)
    (hbo : BoxOn r i F sp box n M) (hbl : BoxNotLib r i sp box n M)
    -- the start's internal premises about the run
    (hdo : DtorsOthers r i F K n M) (hkeys : KeysHeld r i K n M) (hgot : StackGotApart rt sp)
    (hbx : BoxOthers r i F sp box B n M) (hnr : StartNoRead r i F L box n M) :
    StartSafeAt r i n F sp t0.tb p wp tp x0 num M := by
  -- thread `i` is one of `L`'s, its block `L`'s
  obtain ⟨hi, htbL⟩ := hTh.1 (r.s n) (hr0 ▸ reach_run r n) i t0 ht0
  have htls : StartTlsIn L i t0.tb := by rw [htbL]; exact startTlsIn_of hTh.2.2.2 hi hfit
  have hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg :=
    { hC with ok := hok, spawnLib := hspL, spawnMem := hspM, spawnOff := hspO }
  have hLB : StartLibs lib Call Spawn rt L.errnoOff B K (LgBox Call Lg box) :=
    { hC with ok := fun g h ↦ hok g h.1, spawnLib := hspL, spawnMem := hspM, spawnOff := hspO }
  have hsys := hL.sys
  have hlib : TextOk lib := hC.text
  have hR : RegTail lib := regTail_of hkr hkrT
  have hstko : ∀ g q, StkOf L i q → ¬ Call.own g q := stk_not_own hO hi
  have hEo : ∀ g q, InRange ((L.tb i) + L.errnoOff) 4 q → ¬ Call.own g q := fun g q hq ↦
    hO g q ⟨i, hi, .inr (.inr hq)⟩
  have hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q := fun k q hk hq ↦
    hy.not_own_mapped (hLg (k + 1) hk) (.inr hq)
  have hadv : ∀ j, AdvanceL r i n t0.tb F (StartRd L i box tp dp p wp np nl num) (startRs box R) rt sp box tp dp p
      wp np x0 num nl o K B M j := fun j ↦ by
    rcases Nat.lt_or_ge j 23 with hj | hj
    · exact stages_adv hsys hspL hlib hR hln hkts hkst hklz hks hkh hkr hkd hkg hkl hL hLB hLg hy
        (fun q h ↦ hFW q h.wr) hx0 hal hstk htls htbL hap hca hba hwa hk hox hcnt hbo hbl hown hstko hEo hdo hkeys
        hgot hbx hnr j hj
    · rcases Nat.lt_or_ge j 24 with hj' | hj'
      · obtain rfl : j = 23 := by omega
        exact (adv_post (by decide) (adv_atHd12 hsys hspL hlib hy hFW hstk htls hap hca hwa htbL
          (Guard.of_all hk hLg) hcnt hown hox hx0 hki hko hkc)).toL (by decide)
      · exact (adv_none (by unfold startStages; omega)).toL (by omega)
  have hRs : ∀ j d, startRs box R j d d := fun j d ↦ by
    unfold startRs
    split
    · exact ⟨hy.refl d, fun _ _ ↦ rfl⟩
    · exact hy.refl d
  -- at `n`: `DTORS`' key by `DtorsOthers`, the box's block by `BoxOthers` where the stage is before its `free`
  refine startSafeAt_of hadv hRs ht0 rfl hrun hmid (fun j hj ↦ ⟨fun _ ↦ hdo.1, fun h15 ↦ hbx.1 ⟨t0, ht0, ?_⟩⟩) hnM
  exact hj.boxLive hlib hR hL.freeLib h15

variable (lib Call Spawn) in
/-- **The start's statement holds** (`StartSafe`), from the start's internal premises (`start_safe`'s) and the run's
ones (`hrun`): for some live blocks and keys `B`, `K` of the library's contracts (`LibContracts`, so `StartSafe`'s
`LibModel` is not used), every run from `S0`, every thread `i` that stands at `0` at a place of its start, its stack in
`L`'s, and every `M` before the first stop of any thread and the first end of `i`'s start (`StartSafe`'s window).
`StartSafe`'s `SpawnOk` is not used: no step of the start is a spawn (`hspO`). -/
theorem startSafe_of {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop}
    (hok : ∀ g, Lg g → Call.ok g)
    (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hspO : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
      ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free)
    (hln : CxaThreadAtexitLinked)
    {kts kst klz ks kh kr kd kg kl ki ko kc : Nat}
    (hkts : Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts) (hkst : Placed tlsStubCode kst)
    (hklz : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hkrT : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length)))
    (hrun : ∃ (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop), LibContracts rt Call lib L.errnoOff B K ∧
      ∀ (r : Run (arch lib Call Spawn)), r.s 0 = S0 → ∀ (i M : Nat) (t0 : Thr MachineState)
        (sp box tp dp p wp np : BitVec 64) (x0 num nl c : Nat), (r.s 0).thr i = some t0 →
        StartStackIn L i rt sp →
        StartMid rt sp t0.tb box tp dp p wp np num nl c (view t0.st ((r.s 0).view (arch lib Call Spawn) i))
          ((r.s 0).view (arch lib Call Spawn) i) →
        (∀ j, j < M → NoStop (EndStop lib) (r.s j)) →
        (∀ j, j < M → ∀ t', (r.s j).thr i = some t' →
          ¬ StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) →
      DtorsOthers r i F K 0 M ∧ KeysHeld r i K 0 M ∧ StackGotApart rt sp ∧ BoxOthers r i F sp box B 0 M ∧
        StartNoRead r i F L box 0 M) :
    StartSafe lib Call Spawn rt L S0 Lg R F := by
  intro hTh _ hO _hSp r hr0 i M t0 sp box tp dp p wp np x0 num nl o hLg hy hFW hx0 hal ht0 hmode
    hstk hfit hap hca hba hwa hmid hst hend hk hox hcnt hbo hbl
  obtain ⟨B, K, hC, hrun⟩ := hrun
  obtain ⟨hdo, hkeys, hgot, hbx, hnr⟩ := hrun r hr0 i M t0 sp box tp dp p wp np x0 num nl (o 0) ht0 hstk hmid
    hst hend
  exact start_safe hok hspL hspM hspO hln hkts hkst hklz hks hkh hkr hkd hkg hkl hki hko hkc hkrT hTh hC hO r hr0
    hLg (Nat.zero_le M) hy hFW hx0 hal ht0 hmode hstk hfit hap hca hba hwa hmid hk hox hcnt hbo hbl hdo hkeys hgot
    hbx hnr

end

end ProverAsm.Threads.Start
