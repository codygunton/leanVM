module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.Find.Call
public import ProverX64V3Clmul.Hints.Dlog.Ends

/-!
# `GPow::find` meets `FindSpec`

`find_spec`: from `bounded_dlog`'s contract (`DlogSpec`), `GPow::find` on the pinned build meets
its contract. The run: the entry (`entry`), the loop over the coarse index (`outer`), on a hit
`b16`, on a miss the call of `bounded_dlog` (`call_dlog`), and the return (`exit17`). `finish`
turns the state at `b17` and the run's effect into the postcondition.
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement (AtAllocFailure)

public section

/-! ## The model's exponents fit a word -/

/-- `resolveLoop`'s exponent: one `find` gives, plus the divisions before it. -/
theorem resolveLoop_some {find : K → Option Nat} :
    ∀ {n j : Nat} {y : K} {r : Nat}, resolveLoop find n j y = some r →
      ∃ y' k j', find y' = some k ∧ r = k + j' ∧ j' < j + n
  | 0, _, _, _, h => by simp [resolveLoop] at h
  | n + 1, j, y, r, h => by
    simp only [resolveLoop] at h
    split at h
    · rename_i k hk
      exact ⟨y, k, j, hk, (Option.some.inj h).symm, by omega⟩
    · obtain ⟨y', k, j', h1, h2, h3⟩ := resolveLoop_some h
      exact ⟨y', k, j', h1, h2, by omega⟩

/-- The coarse index's exponent of `x`, within `64` divisions: below `2 ^ 64`. -/
theorem resolve_lt {t : GPow} (hinv : t.Inv) {x : K} {r : Nat} (h : t.resolve x = some r) :
    r < 2 ^ 64 := by
  obtain ⟨y, k, j, hk, rfl, hj⟩ := resolveLoop_some h
  have hm := ((Index.find_eq_some_iff hinv.coarse_wf).mp hk)
  have := (hinv.coarse y k hm).2
  have := hinv.strides_le
  simp only [stride] at hj
  omega

/-! ## Ranges -/

/-- A byte in two ranges apart is in neither. -/
theorem not_both {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hpa : InRange a n p) (hpb : InRange b m p) : False := by
  unfold Apart at hap; unfold NoWrap at ha hb
  rw [inRange_num rfl ha] at hpa
  rw [inRange_num rfl hb] at hpb
  omega

/-- The byte `p` of a region from `b`, as an offset from `b`. -/
theorem add_sub_toNat (b p : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## The return -/

variable [Host] {k : Nat}

/-- **The postcondition at the return**, from the state at `b17` (`AtRet`) and the run's effect
from the entry: the `GPow` unchanged, the table as `bounded_dlog` left it, the `GPow` and its blocks
apart from the table's new blocks (the runtime's or unmapped at the entry), `findBelow` in
EAX:EDX. -/
theorem finish (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {h : GPowHdr} {t : GPow} {tb tb' : Option GPowHdr} {m0 : MachineData} {st : MachineState}
    {r : Option Nat}
    (hrt : RtPre rt (S + findFrame) σ m0) (hg : GPowAt m0.dmem (reg m0 .rdi) h t) (hinv : t.Inv)
    (hheap : HeapOk σ m0 (S + findFrame) (reg m0 .rdi, gpowBytes) (h.blocks t))
    (hofft : OffTable tb ((reg m0 .rdi, gpowBytes) :: h.blocks t))
    (hlk : ConstsOff ((reg m0 .rdi, gpowBytes) :: h.blocks t))
    (hF : Frame rt σ σ' (scratch m0 (S + findFrame)) (TableMem tb') m0 st.data)
    (hhk : HoleKept m0 st.data)
    (htab' : DlogTableAt σ' st.data.dmem tb') (hstep : TableStep tb tb')
    (hswap : LiveSwap σ σ' [] (tableNew tb tb'))
    (hhand : HandedAll (S + findFrame) σ σ' m0 st.data (tableNew tb tb'))
    (hat : AtRet k m0 (reg m0 .rdx) (reg m0 .r13) r st) (hlt : ∀ v, r = some v → v < 2 ^ 64)
    (hr : t.findBelow ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ (reg m0 .rdx).toNat =
      r.filter (· < (reg m0 .rdx).toNat)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ∃ σ' tb', GPowPost rt (S + findFrame) σ σ' (reg m0 .rdi) h h t t (TableMem tb') tb tb' m0
        st'.data ∧ DlogTableAt σ' st'.data.dmem tb' ∧ TableStep tb tb' ∧
        OffTable tb' ((reg m0 .rdi, gpowBytes) :: h.blocks t) ∧
        OptU32 st'.data (t.findBelow ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ (reg m0 .rdx).toNat) ∧
        ∀ p, InRange (reg m0 .rdi) gpowBytes p ∨ InRegions (h.blocks t) p →
          st'.data.dmem.get? p = m0.dmem.get? p) ∨
      AtAllocFailure st') st := by
  set n := S + findFrame
  set a := reg m0 .rdi
  obtain ⟨hlive, hamap, hdis, hnown, -⟩ := hheap
  have hT : n ≤ (rspOf m0).toNat := hrt.1.1
  -- A byte of the `GPow` or of its blocks: not the runtime's, mapped, off the stack and apart from
  -- the table's memory.
  have hobj : ∀ p, InRange a gpowBytes p ∨ InRegions (h.blocks t) p →
      ¬ σ.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratch m0 n p := by
    intro p hp
    have hs : ¬ scratch m0 n p := fun hs ↦ by
      rw [scratch_iff hT] at hs
      rcases hp with hp | ⟨b, hb, hin⟩
      · have := off_stack hdis hT List.mem_cons_self hp; omega
      · have := off_stack hdis hT (List.mem_cons_of_mem _ hb) hin; omega
    rcases hp with hp | ⟨b, hb, hin⟩
    · refine ⟨hnown p ⟨_, List.mem_singleton_self _, hp⟩, ?_, hs⟩
      have := hamap _ hp
      rwa [add_sub_toNat] at this
    · obtain ⟨hbl, hbm, -⟩ := hlive b hb
      have e := add_sub_toNat b.1 p
      refine ⟨?_, ?_, hs⟩
      · have := hrt.2.2.1.1 b hbl _ hin
        rwa [e] at this
      · have := hbm _ hin
        rwa [e] at this
  have hoffT : ∀ p, InRange a gpowBytes p ∨ InRegions (h.blocks t) p → ¬ TableMem tb' p := by
    intro p hp hT'
    obtain ⟨hown, hmap, -⟩ := hobj p hp
    obtain ⟨R, hR, hin⟩ : ∃ R ∈ (a, gpowBytes) :: h.blocks t, InRange R.1 R.2 p := by
      rcases hp with hp | ⟨b, hb, hin⟩
      · exact ⟨_, List.mem_cons_self, hp⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hin⟩
    have hRnw : NoWrap R.1 R.2 := hdis.1 R (List.mem_cons_of_mem _ hR)
    rcases hT' with hT' | ⟨g, hg', hb⟩
    · exact not_both (hofft R hR).1 hRnw htab'.2.1 hin hT'
    · subst hg'
      cases tb with
      | some g0 =>
        have e : g = g0 := Option.some.inj (hstep rfl)
        subst e
        obtain ⟨b, hbm, hbin⟩ := hb
        obtain ⟨-, -, -, -, -, hbuilt⟩ := htab'
        exact not_both ((hofft R hR).2 g rfl b hbm) hRnw (hbuilt.2.2.1 b hbm).2.2 hin hbin
      | none =>
        obtain ⟨b, hbm, hbin⟩ := hb
        obtain ⟨-, -, hall⟩ := hhand b hbm
        have := (hall _ hbin).1
        rw [add_sub_toNat] at this
        rcases this with h' | h' | h'
        · exact hown h'
        · exact not_isNone_of_isSome hmap h'
        · exact h'
  -- The `GPow` and its blocks: apart from `TABLE` and the blocks it had (`hofft`), and from the
  -- ones it gained, whose bytes were the runtime's or unmapped.
  have hofft' : OffTable tb' ((a, gpowBytes) :: h.blocks t) := by
    intro R hR
    refine ⟨(hofft R hR).1, fun g hg' b hb ↦ ?_⟩
    cases tb with
    | some g0 =>
      obtain rfl : g = g0 := Option.some.inj (hg'.symm.trans (hstep rfl))
      exact (hofft R hR).2 _ rfl b hb
    | none =>
      subst hg'
      have hRpos : 0 < R.2 := by
        rcases List.mem_cons.mp hR with rfl | hR'
        · show 0 < gpowBytes; decide
        · exact hg.blocks_pos hinv hR'
      refine apart_of_notIn hRpos (htab'.2.2.2.2.2.blocks_pos hb)
        (hdis.1 R (List.mem_cons_of_mem _ hR)) fun j hj hin ↦ ?_
      have hin' : InRange a gpowBytes (b.1 + BitVec.ofNat 64 j) ∨
          InRegions (h.blocks t) (b.1 + BitVec.ofNat 64 j) := by
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact .inl hin
        · exact .inr ⟨R, hR', hin⟩
      obtain ⟨hown, hmap, -⟩ := hobj _ hin'
      rcases ((hhand b hb).2.2 j hj).1 with h' | h' | h'
      · exact hown h'
      · exact not_isNone_of_isSome hmap h'
      · exact h'
  refine exit17 hp hdk (StackOk.mono hrt.1 (by simp only [n, findFrame]; omega)) hat.pc hat.rsp
    hat.map hat.pushed hat.r13 fun st' hpc' hrsp' hsv hd hdf hrax hrdx ↦
      .done _ (.inl ⟨hpc', hrsp', σ', tb', ⟨hdf.trans hat.df, ?_, ?_, ?_, ?_, .inl rfl, ?_⟩,
        hd ▸ htab', hstep, hofft', ?_, fun p hp ↦ ?_⟩)
  · exact RtPost.of_frame hsv ((hF.congr hd).mono (fun _ h ↦ h) fun _ h ↦ .inr (.inr h))
      fun _ h ↦ h
  · rintro p ⟨R, hR, hin⟩ ho
    rw [List.mem_singleton] at hR; subst hR
    obtain ⟨hown, hmap, -⟩ := hobj p (.inl hin)
    rcases hF.2.2.2.2.1 p ho with h' | h' | h'
    · exact hown h'
    · exact not_isNone_of_isSome hmap h'
    · exact hoffT p (.inl hin) h'
  · refine hg.of_agree fun p hp ↦ ?_
    obtain ⟨hown, hmap, hs⟩ := hobj p hp
    exact (hF.congr hd).get_eq hown hs (hoffT p hp) hmap
  · intro b
    rw [hswap b]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_append]
    constructor
    · rintro (h' | h')
      · by_cases hb : b ∈ h.blocks t
        · exact .inr (.inl hb)
        · exact .inl ⟨h', hb⟩
      · exact .inr (.inr h')
    · rintro (⟨h', -⟩ | h' | h')
      · exact .inl h'
      · exact .inl (hlive b h').1
      · exact .inr h'
  · refine ⟨fun b hb ↦ ?_, fun R hR ↦ hlk R (List.mem_cons_of_mem _ hR),
      ⟨fun R hR ↦ hdis.1 R (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR)),
        hdis.2.of_cons.of_cons⟩, fun p hp hn ↦ by rw [hd]; exact hhk p hp hn⟩
    obtain ⟨h1, h2, h3⟩ := hhand b hb
    exact ⟨by rw [hd]; exact h1, h2, h3⟩
  · -- `findBelow` in EAX:EDX.
    rw [hr]
    have hrbx := hat.rbx
    cases hro : r with
    | none =>
      have hal := hat.al
      rw [hro] at hal
      refine ⟨?_, fun _ h ↦ by simp at h⟩
      rw [hrax, hal]
      simp
    | some v =>
      have hv := hlt v hro
      have hrdx' := hat.rdx v hro
      have hal := hat.al
      rw [hro] at hal
      have hult : (reg st.data .rdx).ult (reg st.data .rbx) = decide (v < (reg m0 .rdx).toNat) := by
        rw [hrdx', hrbx]
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      have h32 : (BitVec.ofNat 64 v).setWidth 32 = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_mod_of_dvd _ (by decide)]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [hrax, hult, hal]
        by_cases hvb : v < (reg m0 .rdx).toNat <;> simp [Option.filter, hvb]
      · rw [hrdx, hrdx', h32]
        by_cases hvb : v < (reg m0 .rdx).toNat <;> simp [Option.filter, hvb] at hk
        rw [hk]
  · -- The `GPow` and its blocks keep their bytes.
    obtain ⟨hown, hmap, hs⟩ := hobj p hp
    exact (hF.congr hd).get_eq hown hs (hoffT p hp) hmap


/-! ## The contract -/

/-- **`GPow::find` meets its contract** (`FindSpec`), from `bounded_dlog`'s. -/
theorem find_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Sd : Nat}
    (hdlog : DlogSpec rt Sd) : FindSpec rt (Sd + dlogFrame) := by
  rintro σ h t tb m0 ⟨⟨hrt, hdf, h16, hcs, hg, hinv, hheap, hlk⟩, -, htab, htoff, hvt, hvoff, hct,
    hofft, htboff⟩
  have hheap' := hheap
  obtain ⟨-, hamap, hdis, -, -⟩ := hheap'
  set n := Sd + dlogFrame + findFrame
  have hT : n ≤ (rspOf m0).toNat := hrt.1.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 :=
    KeccakGkr.toNat_sub_of_le (S := 80) (by simp only [n, dlogFrame, findFrame] at hT; omega)
  have hsr : ∀ p, scratchRet m0 n p ↔ (rspOf m0).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
    fun p ↦ scratchRet_iff hT htop
  have hsmap : ∀ p, scratchRet m0 n p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    have hstkN : (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := KeccakGkr.toNat_sub_of_le hT
    have := hrt.1.2.2 (p.toNat - ((rspOf m0).toNat - n)) (by rw [hsr] at hp; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 n + BitVec.ofNat 64 (p.toNat - ((rspOf m0).toNat - n)) = p
      from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hstkN]; rw [hsr] at hp; omega), hstkN]
        rw [hsr] at hp; omega)] at this
  have hfr0 : Mapped m0.dmem (rspOf m0 - 80#64) 88 := fun i hi ↦ hsmap _ (by
    rw [hsr, toNat_add_of_lt (by rw [h80]; omega), h80]
    simp only [n, dlogFrame, findFrame] at hT ⊢; omega)
  have hfrnw : NoWrap (rspOf m0 - 80#64) 88 := by unfold NoWrap; rw [h80]; omega
  have hTo := tableMem_off_stack hrt.1 htab htoff htboff
  refine entry hp hdk hrt.1 hdf hg hinv hamap hdis fun st hin hco hrdx hr15 hpu hs01 hk01 ↦ ?_
  have hW : ∀ p, InRange (rspOf m0 - 40#64) 40 p → scratch m0 n p := fun p hp ↦ by
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (S := 40) (by simp only [n, dlogFrame, findFrame] at hT; omega))
      (by omega)] at hp
    rw [scratch_iff hT]; simp only [n, dlogFrame, findFrame] at hT ⊢; omega
  refine outer hp hdk hco ⟨fun i hi ↦ hk01 _ (hfr0 i hi), hfrnw⟩
    (res := t.resolve ⟨UInt64.ofBitVec (reg m0 .rsi)⟩) (fun st' r hres hf ↦ ?_)
    (fun st' hin' hres ↦ ?_) 64 0 _ st rfl (by decide) hin hrdx hr15 rfl
  · -- A hit in the coarse index.
    have hF : Frame rt σ σ (scratch m0 n) (TableMem tb) m0 st'.data :=
      ((Frame.of_writes hrt hk01 hs01 fun p hp ↦ by
        have := hW p hp; rw [scratch_iff hT] at this; rw [hsr]; omega).congr hf.mem).mono hW
        fun _ h ↦ h.elim
    have hhk : HoleKept m0 st'.data := fun p hp hn ↦ by
      rw [hf.mem]
      exact holeKept_of_writes hrt hs01 (fun p hp ↦ by
        have := hW p hp; rw [scratch_iff hT] at this; rw [hsr]; omega) p hp hn
    refine finish (r := some r) hp hdk hrt hg hinv hheap hofft hlk hF hhk
      (DlogTableAt.of_agree htab (hf.mem ▸ hk01) fun p hp ↦ by
        rw [hf.mem]
        exact hs01 p fun h ↦ hTo p hp (by
          have := hW p h; rw [scratch_iff hT] at this; rw [hsr]; omega))
      (fun _ ↦ rfl) (fun b ↦ by cases tb <;> simp [tableNew]) (fun b hb ↦ by cases tb <;> simp [tableNew] at hb)
      ⟨hf.pc, hf.rsp, hf.rbx, hf.r13, hf.mem ▸ fun i hi ↦ hk01 _ (hfr0 i hi), hf.mem ▸ hpu, hf.df,
        fun v hv ↦ by cases hv; exact hf.rdx, hf.al⟩
      (fun v hv ↦ by cases hv; exact resolve_lt hinv hres) ?_
    simp only [GPow.findBelow, hres, Option.orElse_some]
  · -- A miss: `bounded_dlog`.
    refine call_dlog hp hdk hdlog hrt h16 hcs htab htoff hvt hvoff hct htboff hin' hpu hs01 hk01
      (fun st h ↦ .inr h) fun st'' σ' g hF hhk htab' hstep hswap hhand hat ↦ ?_
    refine finish hp hdk hrt hg hinv hheap hofft hlk hF hhk htab' hstep hswap hhand hat ?_ ?_
    · intro v hv
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact Nat.mod_lt _ (by decide)
    · simp only [GPow.findBelow, hres, Option.orElse_none]

end

#guard_axioms ProverX64V3Clmul.Hints.FindProof.find_spec

end ProverX64V3Clmul.Hints.FindProof
