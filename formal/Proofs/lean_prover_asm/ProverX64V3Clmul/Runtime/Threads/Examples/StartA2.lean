import ProverX64V3Clmul.Runtime.Threads.Examples.StartA1

/-!
# Example (a2) of the start: `start_safe`'s premises at the state of (a1) (threads, the examples)

Example (a2) of the start (C12.09), at the state and on the run of example (a1) (`ex_run`, `Examples/StartA1.lean`):
two threads in `exL`, thread 0 back from `drain` at `replicate`'s wait and alone moving, the worker at
`thread_start`'s entry on `exD`, the witness library in the state `exG` (the box its one live block).

`start_a2`: on a host as (a1)'s whose image leaves the box (`BoxOffImg`), whose runtime GOT slots lie below
`0x40000000` (`a2Check`), with the start's functions placed, `CxaThreadAtexitLinked` and `register`'s end at no place
of the library, the premises that `startSafe_of`'s `hrun` asks hold on that run at every moment `M`, at the
witness's live blocks and keys (`WLib.B`, `WLib.K`): `DtorsOthers` (`DTORS` stays `0`), `KeysHeld` (the worker makes
no step), `StackGotApart`, `BoxOthers` (the box a block of `exG` from the entry on), `StartNoRead` (thread 0's wait reads
only the pool's counts). With (a1)'s premises of `StartSafe`, `start_safe` gives the worker's `StartSafeAt` there, no
premise left. The recorded host's closure is `ProverAsm/P03/StartA2.lean`.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Start ProverX64V3Clmul.Ntt.ReplicateFn

/-- **The runtime's GOT slots lie below `0x40000000`**, by the labels' numbers `f`. -/
def a2Check (f : Label → Option Nat) : Bool :=
  runtimeSyms.all fun l ↦ lowB f 0x40000000 (gotLabel l, 0, 8)

section
variable [Host]

/-- **A byte of a runtime GOT slot lies below `0x40000000`.** -/
theorem got_low {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hG : a2Check f = true)
    {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : (gotAddr l + BitVec.ofNat 64 i).toNat < 0x40000000 := by
  obtain ⟨a, -, ea, hle⟩ := at_of_low hf (by norm_num) (List.all_eq_true.mp hG l hl)
  have e : LabRegion.at (gotLabel l, 0, 8) = gotAddr l := by simp [LabRegion.at, gotAddr, addrOf]
  rw [e] at ea
  have := inRange_nat (by omega) (inRange_add (a := gotAddr l) (n := 8) (by norm_num) hi)
  simp only at hle
  omega

/-- **The start's stack holds no runtime GOT slot** (`StackGotApart`), for a library whose stack budget is at most
`0x8000`. -/
theorem ex_gotApart {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a)
    (hG : a2Check f = true) (rt : Runtime) (hb : rt.budget ≤ 0x8000) : StackGotApart rt exSp1 := by
  intro l hl i hi h
  have hD8 : startDepth rt ≤ 0x8800 := by unfold startDepth startFrames; omega
  have := win_nat hD8 h
  have := got_low hf hG hl hi
  omega

/-- **Example (a2): `start_safe`'s premises at the state of (a1).** On a host as `ex_run`'s whose `DTORS` is 8-aligned,
whose image leaves the box (`BoxOffImg`), whose runtime GOT slots lie below `0x40000000` (`a2Check`), with the start's
functions placed, `CxaThreadAtexitLinked` and `register`'s end at no place of the library: on `ex_run`'s run from
the state with thread 0 at `replicate`'s wait and the worker at `thread_start`'s entry, the library in `exG`, at
every moment `M`, the premises of `startSafe_of`'s `hrun` hold at the witness's live blocks and keys, and the worker's
`StartSafeAt` holds (`start_safe`, every premise met). -/
theorem start_a2 (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart) (lib : Int64 → Prop)
    (hT : TextOk lib) (hD : DtpoffIn 160) (hfit : StartTlsFit) (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hB : a1Check f = true)
    (hG : a2Check f = true) {k : Nat} (hk : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k)
    (hk0 : ∀ x ≤ 18, ∀ l ∈ stopLs, Kraken.label! l ≠ Host.addrOf (k + 109 + x))
    (rt : Runtime) (hb : rt.budget ≤ 0x8000) (hImg : BoxOffImg) (hln : CxaThreadAtexitLinked)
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
    (hkrT : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length))) :
    ∃ (C : LibCalls (Start.WLib ThS)) (r : Run (arch lib C noSpawn)),
      r.s 0 = exS0 k ∧ (∀ n, r.who n = 0) ∧ LibContracts rt C lib exL.errnoOff WLib.B WLib.K ∧
      ∀ M, (DtorsOthers r 1 (fun _ ↦ False) WLib.K 0 M ∧ KeysHeld r 1 WLib.K 0 M ∧ StackGotApart rt exSp1 ∧
          BoxOthers r 1 (fun _ ↦ False) exSp1 exBox WLib.B 0 M ∧ StartNoRead r 1 (fun _ ↦ False) exL exBox 0 M) ∧
        StartSafeAt r 1 0 (fun _ ↦ False) exSp1 (exL.tb 1) exL.p exL.wp exTp 1 1 M := by
  obtain ⟨C, r, hr0, hwho, hTh, hLC, hOA, -, hok, -, hlib, hv1, hmem, hthr1, hW, hy, hmid, -, -, hM⟩ :=
    ex_run hA hS hO lib hT hD hfit hf hB hk hk0 rt hb
  -- `DTORS` is `0` on the worker's view at every moment
  have h0 : WordAt exD (addrOf dtorsKeyLabel) 8 0 :=
    exD_word hf hB hfit hD (List.mem_append_right _ dtors_memI) (o := 0) (w := 8) (by norm_num) (by simp) (by simp)
  have hz : ∀ n, WordAt ((r.s n).view (arch lib C noSpawn) 1) (addrOf dtorsKeyLabel) 8 0 := fun n ↦ by
    rw [hv1]
    exact dtors_tr (fun q hq ↦ hmem n q (dtors_off hf hB hq)) h0
  have hdk : ∀ n, DtorsKey r 1 WLib.K 0 n := fun n v hv hw ↦ absurd (hw.2.symm.trans (hz n).2) hv
  have hdo : ∀ M, DtorsOthers r 1 (fun _ ↦ False) WLib.K 0 M := fun _ ↦
    ⟨hdk 0, fun k _ _ _ _ _ ↦ ⟨hdk (k + 1), fun v hv hw ↦ absurd (hw.2.symm.trans (hz k).2) hv⟩⟩
  -- the worker makes no step
  have hkeys : ∀ M, KeysHeld r 1 WLib.K 0 M := fun _ _ _ _ _ _ ⟨j, _, _, hIS, _⟩ ↦
    absurd (hIS.1.symm.trans (hwho j)) (by decide)
  -- the box is `exG`'s block from the entry on
  have hbx : ∀ M, BoxOthers r 1 (fun _ ↦ False) exSp1 exBox WLib.B 0 M := fun _ ↦
    ⟨fun _ ↦ by rw [hlib 0]; exact ⟨rfl, rfl, hImg⟩, fun k _ _ _ _ _ h ↦ by rw [hlib] at h ⊢; exact h⟩
  -- thread 0's steps read only the pool's counts
  have hex : WordAt exD (exL.p + BitVec.ofNat 64 poolExited) 8 0 :=
    exD_word hf hB hfit hD (e := (0x40000180#64, 0, 8)) (hi_mem (by simp [hiWs])) (o := 0) (w := 8) (by decide)
      (by decide) (by decide)
  have hap : ∀ q, InRange (exL.p + BitVec.ofNat 64 poolExited) 8 q → ¬ EntryB exL.p q := fun q h1 h2 ↦ by
    have := inR 0x40000180 8 h1
    have := inR 0x40000100 8 h2
    omega
  have hnw : exL.p.toNat + (poolExited + 8) ≤ 2 ^ 64 := by decide
  have hQ := repl_quietAt (sp := exSp0) hk hnw
  have hnr : ∀ M, StartNoRead r 1 (fun _ ↦ False) exL exBox 0 M := fun _ k _ _ _ _ t' ht' _ q hWq hR ↦ by
    rw [hwho k] at ht' hR
    obtain ⟨t, ht, -, -, hI⟩ := (hW k).pos
    obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
    rw [view_nobytes (hW k).buf] at hR
    have hl : ¬ lib t.st.pc := repl_offLib hT hk (X64.view t.st (r.s k).mem) hI
    have hc : Counts exL.p q := by
      rcases hQ.quiet _ hI with ⟨-, j, hw⟩ | hs | ⟨-, hs⟩
      · exact absurd hw ((hW k).not_waited hex hap j)
      · obtain ⟨o, ho, -⟩ := Lift.reads_rd hl (step1Acc_iff.mpr hs) hR
        exact nomatch ho
      · exact Lift.reads_rd hl (step1Acc_iff.mpr hs) hR
    rcases hc with hc | hc
    all_goals
      first
      | have := inR 0x40000100 8 hc
      | have := inR 0x40000180 8 hc
      rcases hWq with h | h | h
      · have := inR 0x60010000 0x10000 h; omega
      · have := inR 0x300000000000 24 h; omega
      · have := inR 0x700016F8 4 h; omega
  refine ⟨C, r, hr0, hwho, hLC, fun M ↦ ⟨⟨hdo M, hkeys M, ex_gotApart hf hG rt hb, hbx M, hnr M⟩, ?_⟩⟩
  obtain ⟨hkeep, hcount, hbox, hbnl⟩ := hM M
  exact start_safe (fun g _ ↦ hok g) (fun _ _ _ _ _ _ h ↦ False.elim h) (fun _ _ _ _ _ _ h ↦ False.elim h)
    (fun _ _ _ _ _ _ h ↦ False.elim h) hln hkts hkst hklz hks hkh hkr hkd hkg hkl hki hko hkc hkrT hTh hLC hOA r
    rfl (fun k _ ↦ hlib k) (Nat.zero_le M) hy (fun _ _ h ↦ h) (by norm_num) hal (hthr1 0) rfl (ex_stackIn rt hb)
    hfit (ex_stackApart hf hB rt hb) (ex_countApart hf hB) (ex_boxApart hf hB) (ex_wordsApart hf hB hfit hD) hmid
    hkeep le_rfl hcount hbox hbnl (hdo M) (hkeys M) (ex_gotApart hf hG rt hb) (hbx M) (hnr M)

end

end ProverAsm.Threads.Examples
