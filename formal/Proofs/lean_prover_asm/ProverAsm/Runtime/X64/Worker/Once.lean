module

public import ProverAsm.Runtime.X64.Worker.Frm
public meta import ProverAsm.Runtime.X64.Worker.Frm
public import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.OnceThreadHandle
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.OnceThreadHandle
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import all Kraken.X64.Semantics

/-!
# The worker publishes its handle

`OnceLock::initialize` (at `234142` of the pinned assembly) on the worker's own entry `e` of the pool's array, whose
`Once` word is `3`: `Once::call` runs the closure (at `238536`), which moves the handle from the caller's slot to `e`.

- `closure_run`: the closure's run, in the steps that `OnceCallIn` asks of it;
- `Ok.onceCall`: the call of `Once::call` as one step of the thread;
- `init_run`: `initialize`.
-/

namespace ProverAsm.Runtime.Worker.Once

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff not_isNone_of_isSome)

@[expose] public section

/-- `initialize`'s entry. Regions: `0` the frame, 48 bytes; `1` the entry `e`, its handle and its `Once` word. -/
def I0 : SState := cutS [56, 12] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)] [] [] [] [⟨1, 8, 4, .lit 3⟩]

def I17 : SState := cutS [56, 12] [(.rsp, .ptr 0 8)] [] [] [] []

/-- The closure's entry. Regions: `0` the 8 bytes it pushes; `1` the reference to its captures; `2` its captures: the
slot's address and the entry's; `3` the slot; `4` the entry's handle. -/
def C0 : SState :=
  cutS [16, 8, 24, 8, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)] []
    [(.load 1 0 8, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0)] [] []

/-- The closure's ranges, its data at `q`. -/
def ranges (q slot e : BitVec 64) : List (BitVec 64 × Nat) :=
  [(q, 8), (q + BitVec.ofNat 64 8, 24), (slot, 8), (e, 8)]

/-- What the closure does, from `Once::call`'s entry `m`: the handle `t` is in the entry, the slot is empty. -/
def Moves (S : Nat) (q slot e t : BitVec 64) (m m1 m2 : MachineData) : Prop :=
  WordAt m2.dmem e 8 t.toNat ∧ WordAt m2.dmem slot 8 0 ∧
    SameOutside m1.dmem m2.dmem fun p ↦ scratch m (S + onceFrame) p ∨ InWords (ranges q slot e) p

end

set_option Elab.async false

section
open ProverX64V3Clmul.Std.GetOrInitClosure0
sym_walk w0 := run code jumpTargets [] 0 I0
sym_walk w17 := run code jumpTargets [] 17 I17
end

sym_walk wC := run ProverX64V3Clmul.Runtime.OnceThreadHandle.code ProverX64V3Clmul.Runtime.OnceThreadHandle.jumpTargets
  [] 0 C0

public section

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {T S k kc : Nat} {tb q slot e t : BitVec 64} {Post : OneThread X → Prop} {m m1 : MachineData}

/-- **The closure's run** from a state `m1` where `Once::call`, entered at `m`, calls it. -/
theorem closure_run (hsep : ∀ q, M q → ¬ H.ro q) (hp : Placed ProverX64V3Clmul.Runtime.OnceThreadHandle.code kc)
    (hS : 8 ≤ S) (hk : Stk M m (S + onceFrame)) (hmap : ∀ q, M q ∨ H.ro q → (m.dmem.get? q).isSome)
    (hR : Ranges H M m (S + onceFrame) (ranges q slot e) []) (hsi : reg m .rsi = q)
    (hdi : reg m .rdi = e + BitVec.ofNat 64 8)
    (hstk : ∀ i < 4, ¬ scratchRet m (S + onceFrame) (e + BitVec.ofNat 64 (8 + i)))
    (hoff : ∀ i < 4, ¬ InWords (ranges q slot e) (e + BitVec.ofNat 64 (8 + i)))
    (h0 : WordAt m.dmem q 8 (q + BitVec.ofNat 64 8).toNat) (h1 : WordAt m.dmem (q + BitVec.ofNat 64 8) 8 slot.toNat)
    (h2 : WordAt m.dmem (q + BitVec.ofNat 64 16) 8 e.toNat) (h3 : WordAt m.dmem slot 8 t.toNat) (ht : t ≠ 0#64)
    (hs0 : slot ≠ 0#64) (hc : OnceCallback rt S σ m m1) :
    Eventually (step0In Host.exe rt M M)
      (fun st ↦ RetOf (fun m1 m2 ↦ OnceReturn m m1 m2 ∧ Moves S q slot e t m m1 m2) m1 st ∨ AtStop st)
      ⟨m1, Host.addrOf (kc + 0)⟩ := by
  obtain ⟨⟨j, hj, hr⟩, hal, hrdi, hdf, hkp, hso, hrt⟩ := hc
  have hle := hk.le
  have htop := hk.top
  have h112 : onceFrame = 112 := rfl
  have hn : (rspOf m1).toNat = (rspOf m).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  have hsub : ∀ p, scratchRet m1 8 p → scratchRet m (S + onceFrame) p := fun p hp ↦ by
    rw [scratchRet_iff (by omega) (by omega)] at hp
    rw [scratchRet_iff hle htop]
    omega
  have hk1 : Stk M m1 (8 + 0) := ⟨by omega, by omega, hal, fun p hp ↦ hk.own p (hsub p hp)⟩
  have hR1 : Ranges H M m1 (8 + 0) (ranges q slot e) [] :=
    ⟨hR.own, fun r hr i hi hq ↦ hR.off r hr i hi (hsub _ hq), hR.apart, hR.ro, hR.wrap⟩
  have hmap1 : ∀ p, M p ∨ H.ro p → (m1.dmem.get? p).isSome := fun p hp ↦ hkp p (hmap p hp)
  -- The closure's bytes are as at `Once::call`'s entry.
  have keep : ∀ p, InWords (ranges q slot e) p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hso p fun h' ↦ by
    rcases h' with h' | h'
    · obtain ⟨r, hr', hq⟩ := hp
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      refine hR.off r hr' i hi ?_
      unfold onceFrameAt at h'
      have hnw : NoWrap (rspOf m - BitVec.ofNat 64 onceFrame) onceFrame := by
        unfold NoWrap
        rw [toNat_sub_of_le (by omega)]
        omega
      rw [Sym.inRange_iff hnw, toNat_sub_of_le (by omega)] at h'
      rw [scratchRet_iff hle htop]
      omega
    · rw [hdi] at h'
      obtain ⟨i, hi, rfl⟩ := inRange_off h'
      rw [addr_add] at hp
      exact hoff i hi hp
  have wk : ∀ (r : BitVec 64 × Nat) (_ : r ∈ ranges q slot e) (o v : Nat), o + 8 ≤ r.2 →
      WordAt m.dmem (r.1 + BitVec.ofNat 64 o) 8 v → WordAt m1.dmem (r.1 + BitVec.ofNat 64 o) 8 v :=
    fun r hr' o v ho hw ↦ hw.of_agree fun i hi ↦ keep _ ⟨r, hr', by
      rw [addr_add]
      exact inRange_at (hR.wrap r (List.mem_append_left _ hr')).1 (by omega)⟩
  have v0 := wk (q, 8) (by simp [ranges]) 0 _ (Nat.le_refl 8) (at0 h0)
  have v1 := wk (q + BitVec.ofNat 64 8, 24) (by simp [ranges]) 0 _ (show 0 + 8 ≤ 24 by decide) (at0 h1)
  have v2 := wk (q + BitVec.ofNat 64 8, 24) (by simp [ranges]) 8 e.toNat (show 8 + 8 ≤ 24 by decide) (by
    show WordAt _ (q + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) _ _
    rw [addr_add]
    exact h2)
  have v3 := wk (slot, 8) (by simp [ranges]) 0 _ (Nat.le_refl 8) (at0 h3)
  have hwf : (bodyEnv m1 8 (ranges q slot e) [] (fun _ ↦ 0) 0 m1).WFRo := body_wf_of hmap1 hsep hk1 hR1
  have hm : Match (bodyEnv m1 8 (ranges q slot e) [] (fun _ ↦ 0) 0 m1) C0 m1 :=
    body_match rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨frame_top.symm, (hrdi.trans hsi).trans (BitVec.add_zero _).symm, trivial⟩ trivial
      ⟨(load_reg rfl v0).trans (BitVec.add_zero _).symm, (load_reg rfl v1).trans (BitVec.add_zero _).symm,
        (load_reg rfl v2).trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (bodyEnv m1 8 (ranges q slot e) [] (fun _ ↦ 0) 0 m1).regions[r]? = some (b, n) → ∀ i < n,
        M (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
    have hb : ((frameOf m1 8, 8 + 8) :: (ranges q slot e ++ []))[r]? = some (b, n) := hb
    rcases r with _ | r
    · cases hb
      exact frame_own hk1 hi
    · rw [List.getElem?_cons_succ, List.append_nil] at hb
      exact hR.own _ (List.mem_of_getElem? hb) i hi
  refine (Eventually.of_imp (fun s P hs ↦ .inl (step1Acc_iff.mp hs))
    (run_reachesAcc (Rd := M) (Wr := M) hp wC hwf (fun lf hlf ↦ ?_) hm hreg fun r b n hb _ ↦ hreg r b n hb)).monoR
    fun st ⟨lf, hlf, hh⟩ ↦ .inl ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> exact trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact absurd ((load_reg rfl v1).symm.trans (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hh.2.1.1)))) hs0
  · exact absurd ((load_reg rfl v3).symm.trans (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hh.2.1.1)))) ht
  obtain ⟨hm2, -, hpc⟩ := hh
  have hO : writesOk wC.S2 = true := by decide +kernel
  have hin : ∀ p, Written (bodyEnv m1 8 (ranges q slot e) [] (fun _ ↦ 0) 0 m1) wC.S2 p →
      ((frameOf m1 8).toNat ≤ p.toNat ∧ p.toNat < (frameOf m1 8).toNat + 8) ∨ InWords (ranges q slot e) p :=
    fun p hp ↦ written_in hm2 hwf (by decide +kernel) hO hp
  have hf1 := frame_toNat hk1
  have hso2 : SameOutside m1.dmem st.data.dmem (Written (bodyEnv m1 8 (ranges q slot e) [] (fun _ ↦ 0) 0 m1) wC.S2) :=
    hm2.sameOutside_ro hwf
  have hkp2 : Kept m1.dmem st.data.dmem := hm2.kept_ro hwf
  refine ⟨?_, ?_, ⟨⟨fun r hr' ↦ ?_, hkp2⟩, hm2.df.trans hdf, fun p hp ↦ hso2 p fun hw ↦ ?_, fun p _ hnone ↦ ?_⟩,
    ?_, ?_, fun p hp ↦ hso2 p fun hw ↦ hp ?_⟩
  · have hmp : Mapped m1.dmem (rspOf m1) 8 := fun i hi ↦ hmap1 _ (.inl (hk1.own _ (by
      rw [scratchRet_iff (by omega) (by omega), toNat_add_of_lt (by omega)]
      omega)))
    have hb0 : (bodyEnv m1 8 (ranges q slot e) [] (fun _ ↦ 0) 0 m1).base 0 + BitVec.ofNat 64 8 = rspOf m1 := frame_top
    rw [show st.pc = Int64.ofBitVec _ from hpc, load_reg hb0 (wordAt_ret hmp)]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm2.regs .rsp (.ptr 0 16) rfl).trans ?_
    show rspOf m1 - 8#64 + 16#64 = rspOf m1 + 8#64
    bv_omega
  · have hreg : wC.S2.reg r = some (.reg r) := by cases r <;> first | (cases hr'; done) | rfl
    exact hm2.regs r _ hreg
  · -- Neither `Once::call`'s stack nor its word.
    rcases hin p hw with h' | h'
    · rcases hp with hp | hp
      · have hd : (rspOf m - rspOf m1).toNat = j := by
          rw [BitVec.toNat_sub_of_le (by show (rspOf m1).toNat ≤ (rspOf m).toNat; omega)]
          omega
        have hnw : NoWrap (rspOf m1) (j + 8) := by unfold NoWrap; omega
        rw [hd, Sym.inRange_iff hnw] at hp
        omega
      · rw [hdi] at hp
        obtain ⟨i, hi, rfl⟩ := inRange_off hp
        rw [addr_add] at h'
        refine hstk i hi ?_
        rw [scratchRet_iff hle htop]
        omega
    · rcases hp with hp | hp
      · obtain ⟨r, hr', hq⟩ := h'
        obtain ⟨i, hi, rfl⟩ := inRange_off hq
        refine hR.off r hr' i hi ?_
        have hd : (rspOf m - rspOf m1).toNat = j := by
          rw [BitVec.toNat_sub_of_le (by show (rspOf m1).toNat ≤ (rspOf m).toNat; omega)]
          omega
        have hnw : NoWrap (rspOf m1) (j + 8) := by unfold NoWrap; omega
        rw [hd, Sym.inRange_iff hnw] at hp
        rw [scratchRet_iff hle htop]
        omega
      · rw [hdi] at hp
        obtain ⟨i, hi, rfl⟩ := inRange_off hp
        rw [addr_add] at h'
        exact hoff i hi h'
  · -- The hole.
    rw [hso2 p fun hw ↦ ?_]
    · exact hnone
    · refine not_isNone_of_isSome (hmap1 p (.inl ?_)) hnone
      rcases hin p hw with h' | ⟨r, hr', hq⟩
      · refine hk1.own p ?_
        rw [scratchRet_iff (by omega) (by omega)]
        omega
      · obtain ⟨i, hi, rfl⟩ := inRange_off hq
        exact hR.own r hr' i hi
  · have hw := word_written hm2 (r := 4) (o := 0) (n := 8) (b := e) (sz := 8) rfl (by decide) (v := .load 3 0 8)
      (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [load_reg rfl v3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
    exact hw
  · have hw := word_written hm2 (r := 3) (o := 0) (n := 8) (b := slot) (sz := 8) rfl (by decide) (v := .lit 0)
      (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
    exact hw
  · rcases hin p hw with h' | h'
    · left
      rw [scratch_iff hle]
      omega
    · exact .inr h'

/-- **`Once::call`** on the worker's own `Once` word, `3`: one step of the thread, the closure's run inside it. -/
theorem onceCall (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hp : Placed ProverX64V3Clmul.Runtime.OnceThreadHandle.code kc) (hS : 8 ≤ S)
    (hk : Stk M c.st.data (S + onceFrame)) (hpc : c.st.pc = Kraken.label! onceCallLabel)
    (hR : Ranges H M c.st.data (S + onceFrame) (ranges q slot e) []) (hsi : reg c.st.data .rsi = q)
    (hdi : reg c.st.data .rdi = e + BitVec.ofNat 64 8) (hdx : reg c.st.data .rdx = addrOf handleVtableLabel)
    (hen : NoWrap e 12)
    (hown : ∀ i < 4, M (e + BitVec.ofNat 64 (8 + i)))
    (hstk : ∀ i < 4, ¬ scratchRet c.st.data (S + onceFrame) (e + BitVec.ofNat 64 (8 + i)))
    (hoff : ∀ i < 4, ¬ InWords (ranges q slot e) (e + BitVec.ofNat 64 (8 + i)))
    (h0 : WordAt c.st.data.dmem q 8 (q + BitVec.ofNat 64 8).toNat)
    (h1 : WordAt c.st.data.dmem (q + BitVec.ofNat 64 8) 8 slot.toNat)
    (h2 : WordAt c.st.data.dmem (q + BitVec.ofNat 64 16) 8 e.toNat) (h3 : WordAt c.st.data.dmem slot 8 t.toNat)
    (ht : t ≠ 0#64) (hs0 : slot ≠ 0#64) (h4 : WordAt c.st.data.dmem (e + BitVec.ofNat 64 8) 4 3)
    (hsy : ∀ i < 8, H.ro (gotAddr "syscall" + BitVec.ofNat 64 i))
    (her : ∀ i < 8, H.ro (gotAddr "__errno_location" + BitVec.ofNat 64 i)) (hew : NoWrap (gotAddr "__errno_location") 8)
    (hvr : ∀ i < 8, H.ro (addrOf handleVtableLabel + 32#64 + BitVec.ofNat 64 i))
    (hvw : NoWrap (addrOf handleVtableLabel + 32#64) 8)
    (hvt : WordAt d1 (addrOf handleVtableLabel + 32#64) 8 (Kraken.label! handleClosureLabel).toBitVec.toNat)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' →
      Done M (S + onceFrame) (ranges q slot e ++ [(e + BitVec.ofNat 64 8, 4)]) c.st.data c'.st →
      WordAt c'.st.data.dmem e 8 t.toNat → WordAt c'.st.data.dmem slot 8 0 →
      WordAt c'.st.data.dmem (e + BitVec.ofNat 64 8) 4 0 → Runs rt Pk T tb H I J Post c') :
    Runs rt Pk T tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have h112 : onceFrame = 112 := rfl
  have hro : ∀ p, H.ro p → ¬ M p := fun p hp hm ↦ (hs.ro p (h.sub p hm)).1 hp
  have hstM : ∀ p, scratchRet c.st.data (S + onceFrame) p → M p := hk.own
  have he8 : (e + BitVec.ofNat 64 8).toNat = e.toNat + 8 := toNat_add_of_lt (by unfold NoWrap at hen; omega)
  have hnw : NoWrap (e + BitVec.ofNat 64 8) 4 := by unfold NoWrap at hen ⊢; omega
  have hword : ∀ p, InRange (e + BitVec.ofNat 64 8) 4 p → ∃ i < 4, p = e + BitVec.ofNat 64 (8 + i) := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact ⟨i, hi, by rw [addr_add]⟩
  have hwM : ∀ p, InRange (e + BitVec.ofNat 64 8) 4 p → M p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := hword p hp
    exact hown i hi
  have hrM : ∀ p, InWords (ranges q slot e) p → M p := fun p ⟨r, hr, hq⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact hR.own r hr i hi
  have hscM : ∀ p, scratch c.st.data (S + onceFrame) p → M p := fun p hp ↦ hstM p (by
    rw [scratch_iff hle] at hp
    rw [scratchRet_iff hle htop]
    omega)
  have hfrS : ∀ p, onceFrameAt c.st.data p → scratch c.st.data (S + onceFrame) p := fun p hp ↦ by
    have hnw : NoWrap (rspOf c.st.data - BitVec.ofNat 64 onceFrame) onceFrame := by
      unfold NoWrap
      rw [toNat_sub_of_le (by omega)]
      omega
    unfold onceFrameAt at hp
    rw [Sym.inRange_iff hnw, toNat_sub_of_le (by omega)] at hp
    rw [scratch_iff hle]
    omega
  have hvro : ∀ p, InRange (addrOf handleVtableLabel + 32#64) 8 p → H.ro p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact hvr i hi
  have hpre : OncePre rt S c.rt (Kraken.label! handleClosureLabel) c.st.data := by
    refine ⟨h.rtPre hs hle htop hstM, h.df, hk.align, ?_⟩
    rw [hdi, hdx]
    refine ⟨.inl h4, hnw, fun p hp ↦ ⟨(h.mem p (.inl (hwM p hp))).2, ?_⟩, fun l hl i hi hq ↦
      hs.got _ (h.sub _ (hwM _ hq)) l hl i hi (by simp [InRange]), hvt.of_agree fun i hi ↦ h.ro _ (hvr i hi), hvw,
      fun p hp ↦ ⟨fun h' ↦ hro p (hvro p hp) (hstM p h'), fun h' ↦ hro p (hvro p hp) (hwM p h')⟩,
      ⟨fun i hi ↦ (h.mem _ (.inr (.inl (her i hi)))).1, hew, fun i hi h' ↦ hro _ (her i hi) (hstM _ h')⟩,
      apart_of_off (by decide) (by decide) hnw hew fun i hi hq ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := hword p hp
      exact hstk i hi
    · obtain ⟨j, hj, he⟩ := inRange_off hq
      exact hro _ (her j hj) (he ▸ hwM _ (inRange_at hnw hi))
  have hstep : OnceCallIn Host.exe rt (fun p ↦ M p ∨ H.ro p) M c.st fun s ↦
      RetOf (OncePost rt S c.rt (Moves S q slot e t)) c.st.data s ∨ AtStop s := by
    refine ⟨S, c.rt, Kraken.label! handleClosureLabel, M, M, Moves S q slot e t, hpc, hpre, fun p hp ↦ ?_,
      fun p hp ↦ ?_,
      fun _ m1 hc ↦ ?_, fun _ h ↦ h⟩
    · rw [hdi, hdx] at hp
      rcases hp with hp | hp | hp | hp | hp | hp
      · exact .inl (hwM p hp)
      · exact .inr (hvro p hp)
      · obtain ⟨i, hi, rfl⟩ := inRange_off hp
        exact .inr (hsy i hi)
      · obtain ⟨i, hi, rfl⟩ := inRange_off hp
        exact .inr (her i hi)
      · exact .inl (hstM p hp)
      · exact .inl hp
    · rw [hdi] at hp
      exact hp.elim (hwM p) (·.elim (hscM p) id)
    · rw [hp.label (l := handleClosureLabel) (j := 0) rfl]
      exact closure_run (fun p hm hr ↦ hro p hr hm) hp hS hk (fun p hp ↦ (h.mem p (hp.imp id .inl)).1) hR hsi hdi hstk
        hoff h0 h1 h2 h3 ht hs0 hc
  -- What the call did to memory.
  have chain : ∀ s : MachineState, RetOf (OncePost rt S c.rt (Moves S q slot e t)) c.st.data s →
      Kept c.st.data.dmem s.data.dmem ∧ s.data.df = false ∧
      (∀ p, ¬ scratch c.st.data (S + onceFrame) p → ¬ InWords (ranges q slot e) p →
        ¬ InRange (e + BitVec.ofNat 64 8) 4 p → s.data.dmem.get? p = c.st.data.dmem.get? p) ∧
      WordAt s.data.dmem e 8 t.toNat ∧ WordAt s.data.dmem slot 8 0 ∧
      WordAt s.data.dmem (e + BitVec.ofNat 64 8) 4 0 := fun s ⟨_, _, _, hdf, h3', _, _⟩ ↦ by
    obtain ⟨m1, m2, hc, hret, ⟨hq1, hq2, hq3⟩, hk', hw0, hso'⟩ := h3' (by rw [hdi]; exact h4)
    obtain ⟨-, -, -, -, hk1, hso1, -⟩ := hc
    rw [hdi] at hw0 hso' hso1
    have hrng : ∀ r ∈ ranges q slot e, ∀ i < r.2, ¬ (InRange (e + BitVec.ofNat 64 8) 4 (r.1 + BitVec.ofNat 64 i) ∨
        scratch c.st.data (S + onceFrame) (r.1 + BitVec.ofNat 64 i)) := fun r hr i hi h' ↦ by
      rcases h' with h' | h'
      · obtain ⟨j, hj, he⟩ := hword _ h'
        exact hoff j hj (he ▸ ⟨r, hr, inRange_at (hR.wrap r (List.mem_append_left _ hr)).1 hi⟩)
      · refine hR.off r hr i hi ?_
        rw [scratch_iff hle] at h'
        rw [scratchRet_iff hle htop]
        omega
    refine ⟨fun p hp ↦ hk' p (hret.1.2 p (hk1 p hp)), hdf, fun p a1 a2 a3 ↦ ?_,
      hq1.of_agree fun i hi ↦ hso' _ (hrng (e, 8) (by simp [ranges]) i hi),
      hq2.of_agree fun i hi ↦ hso' _ (hrng (slot, 8) (by simp [ranges]) i hi), hw0⟩
    rw [hso' p (fun h' ↦ h'.elim a3 a1), hq3 p (fun h' ↦ h'.elim a1 a2),
      hso1 p fun h' ↦ h'.elim (fun h' ↦ a1 (hfrS p h')) a3]
  refine h.cut hs hK (Q := RetOf (OncePost rt S c.rt (Moves S q slot e t)) c.st.data)
    (.step _ _ (.inl (.inr hstep)) fun s hs' ↦ .done _ (hs'.elim (fun hr ↦ .inr ⟨⟨c.rt, ?_⟩, hr⟩) .inl))
    fun s c' hr hc' ha ↦ ?_
  · obtain ⟨hk', hdf, hsame, -⟩ := chain s hr
    exact h.adv_writes (fun p hp ↦ .inl hp) (fun p hp ↦ hs.got p (h.sub p hp)) hk'
      (fun p hp ↦ hsame p (fun h' ↦ hp (hscM p h')) (fun h' ↦ hp (hrM p h')) fun h' ↦ hp (hwM p h')) hdf
  · obtain ⟨-, -, hsame, w1, w2, w3⟩ := chain s hr
    obtain ⟨r1, r2, hsv, -⟩ := hr
    refine cont c' hc' ⟨ha.pc.trans r1, ?_, fun r hr' ↦ ?_, fun p hp a1 a2 ↦ (ha.mem p hp).trans (hsame p a1
      (fun ⟨r, hr, hq⟩ ↦ a2 ⟨r, List.mem_append_left _ hr, hq⟩)
      fun h' ↦ a2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h'⟩)⟩
      (ha.word w1 (hR.own (e, 8) (by simp [ranges]))) (ha.word w2 (hR.own (slot, 8) (by simp [ranges])))
      (ha.word w3 fun i hi ↦ by rw [addr_add]; exact hown i hi)
    · show c'.st.data.regs.get64 .rsp = _
      rw [ha.regs]
      exact r2
    · show c'.st.data.regs.get64 r = _
      rw [ha.regs]
      exact hsv.1 r hr'

/-- `initialize`'s ranges: its entry of the array, up to the `Once` word, and the caller's slot. -/
@[expose] def initRanges (e slot : BitVec 64) : List (BitVec 64 × Nat) := [(e, 12), (slot, 8)]

/-- **`OnceLock::initialize`** on the entry `e`, whose `Once` word is `3`, with the handle `t` in the caller's `slot`:
the entry holds the handle, its `Once` word is `0`, and the slot is empty. -/
theorem init_run (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hp : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code k)
    (hpC : Placed ProverX64V3Clmul.Runtime.OnceThreadHandle.code kc) (hS : 8 ≤ S)
    (hk : Stk M c.st.data (48 + (S + onceFrame)))
    (hR : Ranges H M c.st.data (48 + (S + onceFrame)) (initRanges e slot) [])
    (hdi : reg c.st.data .rdi = e) (hsi : reg c.st.data .rsi = slot) (hpc : c.st.pc = Host.addrOf (k + 0))
    (h3 : WordAt c.st.data.dmem slot 8 t.toNat) (ht : t ≠ 0#64) (hs0 : slot ≠ 0#64)
    (h4 : WordAt c.st.data.dmem (e + BitVec.ofNat 64 8) 4 3)
    (hsy : ∀ i < 8, H.ro (gotAddr "syscall" + BitVec.ofNat 64 i))
    (her : ∀ i < 8, H.ro (gotAddr "__errno_location" + BitVec.ofNat 64 i)) (hew : NoWrap (gotAddr "__errno_location") 8)
    (hvr : ∀ i < 8, H.ro (addrOf handleVtableLabel + 32#64 + BitVec.ofNat 64 i))
    (hvw : NoWrap (addrOf handleVtableLabel + 32#64) 8)
    (hvt : WordAt d1 (addrOf handleVtableLabel + 32#64) 8 (Kraken.label! handleClosureLabel).toBitVec.toNat)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' →
      Done M (48 + (S + onceFrame)) (initRanges e slot) c.st.data c'.st → WordAt c'.st.data.dmem e 8 t.toNat →
      WordAt c'.st.data.dmem slot 8 0 → WordAt c'.st.data.dmem (e + BitVec.ofNat 64 8) 4 0 →
      Runs rt Pk T tb H I J Post c') : Runs rt Pk T tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have hf := frame_toNat hk
  have he : (e, 12) ∈ initRanges e slot := List.mem_cons_self
  have hsl : (slot, 8) ∈ initRanges e slot := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hen : NoWrap e 12 := (hR.wrap _ (List.mem_append_left _ he)).1
  have hen8 : NoWrap e 8 := Nat.le_trans (Nat.add_le_add_left (by decide) _) hen
  have hsn : NoWrap slot 8 := (hR.wrap _ (List.mem_append_left _ hsl)).1
  have hap : Apart e 12 slot 8 := (List.pairwise_cons.mp hR.apart).1 (slot, 8) (List.mem_singleton_self _)
  refine h.body hs hK hk hR hp (vars := fun _ ↦ 0) (j := 17) w0 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, trivial⟩ ⟨frame_top.symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨h4, trivial⟩ trivial) fun lf hlf s hh c1 hc1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hwf := body_wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 17)).toBitVec) hs h hk hR
  have hF : Frm M 48 (S + onceFrame) (initRanges e slot) [] c.st.data 0 c1.st.data :=
    .entry hk h hs hR hh.1 ha hv (by decide +kernel) (by decide +kernel)
  obtain ⟨hpc1, hret1⟩ := hF.callPc hk hc1 ha hh.2.2
  have hk1 : Stk M c1.st.data (S + onceFrame) := by
    have := hk.call hF.rsp (by decide) (by decide)
    rwa [Nat.zero_add] at this
  have put : ∀ (o : Nat) (v : Sym) (x : BitVec 64), o + 8 ≤ 56 →
      (∀ i < 8, findWrite 0 (o + i) w0.S0.mem = some (v, i)) →
      v.eval (bodyEnv c.st.data 48 (initRanges e slot) [] (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec c.st.data) = x →
      WordAt c1.st.data.dmem (frameOf c.st.data 48 + BitVec.ofNat 64 o) 8 x.toNat := fun o v x ho hw hx ↦ by
    have := written hh.1 ha (r := 0) (o := o) (n := 8) (b := frameOf c.st.data 48) (sz := 56) rfl ho (v := v) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ frame_own hk (by omega)
    rwa [hx] at this
  have a0 : frameOf c.st.data 48 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 =
      frameOf c.st.data 48 + BitVec.ofNat 64 24 := by
    rw [addr_add]
  have a1 : frameOf c.st.data 48 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 =
      frameOf c.st.data 48 + BitVec.ofNat 64 32 := by rw [addr_add]
  have p0 := put 16 (.ptr 0 24) (frameOf c.st.data 48 + BitVec.ofNat 64 24) (by decide) (by decide +kernel) rfl
  have p1 := put 24 (.reg .rsi) slot (by decide) (by decide +kernel) hsi
  have p2 := put 32 (.ptr 1 0) e (by decide) (by decide +kernel) (BitVec.add_zero _)
  have hwv : ∀ (r : Nat) (o n v : Nat) (b : BitVec 64) (sz : Nat),
      (bodyEnv c.st.data 48 (initRanges e slot) [] (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec
        c.st.data).regions[r]? = some (b, sz) → o + n ≤ sz → misses w0.S0 r o n = true →
      (∀ i < n, M (b + BitVec.ofNat 64 (o + i))) → WordAt c.st.data.dmem (b + BitVec.ofNat 64 o) n v →
      WordAt c1.st.data.dmem (b + BitVec.ofNat 64 o) n v := fun r o n v b sz hb ho hm hM hw ↦
    hv.word hh.1 hwf hb ho hm (by decide +kernel) hM hw
  have h31 : WordAt c1.st.data.dmem slot 8 t.toNat := by
    have := hwv 2 0 8 _ slot 8 rfl (by decide) (by decide +kernel) (fun i hi ↦ by
      rw [Nat.zero_add]
      exact hR.own _ hsl i hi) (at0 h3)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have h41 := hwv 1 8 4 _ e 12 rfl (by decide) (by decide +kernel)
    (fun i hi ↦ hR.own _ he (8 + i) (by show 8 + i < 12; omega)) h4
  -- The ranges of the call.
  have hr1 : (rspOf c1.st.data).toNat = (frameOf c.st.data 48).toNat := by
    rw [hF.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hsub : ∀ p, scratchRet c1.st.data (S + onceFrame) p → scratchRet c.st.data (48 + (S + onceFrame)) p :=
    fun p hq ↦ by
      rw [scratchRet_iff (by omega) (by omega)] at hq
      rw [scratchRet_iff hle htop]
      omega
  have hni : ∀ o < 56, (frameOf c.st.data 48 + BitVec.ofNat 64 o).toNat = (frameOf c.st.data 48).toNat + o :=
    fun o ho ↦ toNat_add_of_lt (by omega)
  have fo : ∀ (o n : Nat), 8 ≤ o → o + n ≤ 48 → ∀ i < n,
      M (frameOf c.st.data 48 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c1.st.data (S + onceFrame) (frameOf c.st.data 48 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬ InWords (initRanges e slot) (frameOf c.st.data 48 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n ho hn i hi ↦ by
      rw [addr_add]
      refine ⟨frame_own hk (by omega), fun hq ↦ ?_, frame_ws hk hR (by omega)⟩
      rw [scratchRet_iff (by omega) (by omega), hni _ (by omega)] at hq
      omega
  have fw : ∀ (o n : Nat), o + n ≤ 48 → NoWrap (frameOf c.st.data 48 + BitVec.ofNat 64 o) n := fun o n ho ↦ by
    unfold NoWrap
    rw [hni _ (by omega)]
    omega
  have fa : ∀ (o n : Nat), 8 ≤ o → 0 < n → o + n ≤ 48 → ∀ (b : BitVec 64) (n' z : Nat), (b, z) ∈ initRanges e slot →
      0 < n' → n' ≤ z → NoWrap b z → Apart (frameOf c.st.data 48 + BitVec.ofNat 64 o) n b n' :=
    fun o n ho hn0 hn b n' z hb hn' hz hbw ↦ by
      refine apart_of_off hn0 hn' (fw o n hn) (by unfold NoWrap at hbw ⊢; omega) fun i hi hq ↦
        (fo o n ho hn i hi).2.2 ⟨(b, z), hb, ?_⟩
      exact Nat.lt_of_lt_of_le hq hz
  have hR1 : Ranges H M c1.st.data (S + onceFrame) (ranges (frameOf c.st.data 48 + BitVec.ofNat 64 16) slot e) [] := by
    have hq24 : (frameOf c.st.data 48 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8, 24) =
        ((frameOf c.st.data 48 + BitVec.ofNat 64 24, 24) : BitVec 64 × Nat) := by rw [a0]
    unfold ranges
    rw [hq24]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, ?_, fun _ h ↦ absurd h List.not_mem_nil, fun r hr ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact fun i hi ↦ (fo 16 8 (by decide) (by decide) i hi).1
      · exact fun i hi ↦ (fo 24 24 (by decide) (by decide) i hi).1
      · exact hR.own _ hsl
      · exact fun i hi ↦ hR.own _ he i (Nat.lt_of_lt_of_le hi (show 8 ≤ 12 by decide))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact fun i hi ↦ (fo 16 8 (by decide) (by decide) i hi).2.1
      · exact fun i hi ↦ (fo 24 24 (by decide) (by decide) i hi).2.1
      · exact fun i hi hq ↦ hR.off _ hsl i hi (hsub _ hq)
      · exact fun i hi hq ↦ hR.off _ he i (Nat.lt_of_lt_of_le hi (show 8 ≤ 12 by decide)) (hsub _ hq)
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, false_implies, implies_true]
      refine ⟨⟨?_, fa 16 8 (by decide) (by decide) (by decide) slot 8 8 hsl (by decide) (by decide) hsn,
        fa 16 8 (by decide) (by decide) (by decide) e 8 12 he (by decide) (by decide) hen⟩,
        ⟨fa 24 24 (by decide) (by decide) (by decide) slot 8 8 hsl (by decide) (by decide) hsn,
          fa 24 24 (by decide) (by decide) (by decide) e 8 12 he (by decide) (by decide) hen⟩, ?_⟩
      · unfold Apart
        rw [hni _ (by decide), hni _ (by decide)]
        omega
      · unfold Apart at hap ⊢
        omega
    · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨fw 16 8 (by decide), Nat.succ_pos 7⟩
      · exact ⟨fw 24 24 (by decide), Nat.succ_pos 23⟩
      · exact ⟨hsn, Nat.succ_pos 7⟩
      · exact ⟨hen8, Nat.succ_pos 7⟩
  have hoff : ∀ i < 4, ¬ InWords (ranges (frameOf c.st.data 48 + BitVec.ofNat 64 16) slot e)
      (e + BitVec.ofNat 64 (8 + i)) := fun i hi ⟨r, hr, hq⟩ ↦ by
    have hin : InWords (initRanges e slot) (e + BitVec.ofNat 64 (8 + i)) := ⟨_, he, inRange_at hen (by omega)⟩
    have hen' := hen
    unfold NoWrap at hen'
    have hei : (e + BitVec.ofNat 64 (8 + i)).toNat = e.toNat + (8 + i) := toNat_add_of_lt (by omega)
    simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · obtain ⟨j, hj, hx⟩ := inRange_off hq
      exact (fo 16 8 (by decide) (by decide) j hj).2.2 (hx ▸ hin)
    · obtain ⟨j, hj, hx⟩ := inRange_off hq
      rw [a0] at hx
      exact (fo 24 24 (by decide) (by decide) j hj).2.2 (hx ▸ hin)
    · rw [Sym.inRange_iff hsn, hei] at hq
      unfold Apart at hap
      omega
    · have hq : InRange e 8 (e + BitVec.ofNat 64 (8 + i)) := hq
      rw [Sym.inRange_iff hen8, hei] at hq
      omega
  refine onceCall hs hK hc1 (q := frameOf c.st.data 48 + BitVec.ofNat 64 16) (slot := slot) (e := e) (t := t) hpC hS hk1
    hpc1 hR1 (ha.reg hh.1 (r := .rsi) (v := .ptr 0 16) rfl) (ha.reg hh.1 (r := .rdi) (v := .ptr 1 8) rfl)
    (ha.reg hh.1 (r := .rdx) (v := .label handleVtableLabel) rfl) hen
    (fun i hi ↦ hR.own _ he (8 + i) (by show 8 + i < 12; omega))
    (fun i hi hq ↦ hR.off _ he (8 + i) (by show 8 + i < 12; omega) (hsub _ hq)) hoff (by rw [a0]; exact p0)
    (by rw [a0]; exact p1) (by rw [a1]; exact p2) h31 ht hs0 h41 hsy her hew hvr hvw hvt fun c2 hc2 hd w1 w2 w3 ↦ ?_
  -- Back in `initialize`.
  have hvs : ∀ p, InWords (ranges (frameOf c.st.data 48 + BitVec.ofNat 64 16) slot e ++
      [(e + BitVec.ofNat 64 8, 4)]) p →
      InWords (initRanges e slot) p ∨
        ((frameOf c.st.data 48).toNat ≤ p.toNat ∧ p.toNat < (frameOf c.st.data 48).toNat + 48) := fun p ⟨r, hr, hq⟩ ↦ by
    simp only [ranges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      have hi : i < 8 := hi
      right
      show _ ≤ (frameOf c.st.data 48 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat ∧ _
      rw [addr_add, hni _ (by omega)]
      omega
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      have hi : i < 24 := hi
      right
      show _ ≤ (frameOf c.st.data 48 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat ∧ _
      rw [a0, addr_add, hni _ (by omega)]
      omega
    · exact .inl ⟨_, hsl, hq⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact .inl ⟨_, he, inRange_at hen (Nat.lt_of_lt_of_le hi (show 8 ≤ 12 by decide))⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      have hi : i < 4 := hi
      refine .inl ⟨_, he, ?_⟩
      show InRange e 12 (e + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
      rw [addr_add]
      exact inRange_at hen (by omega)
  have hF2 := hF.back hk (Nat.le_refl _) hd (lo := 48) (by decide) (by decide) hvs fun i hi ↦ frame_ws hk hR hi
  refine hc2.body hs hK hk hR hp (vars := fun _ ↦ 0) (j := 0) w17 (by decide +kernel) (hd.pc.trans hret1)
    (body_match rfl ⟨rfl, rfl, trivial⟩ ⟨hF2.rsp, trivial⟩ trivial trivial trivial trivial)
    fun lf hlf s hh2 c3 hc3 ha3 hv3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hno : ∀ p, M p → c3.st.data.dmem.get? p = c2.st.data.dmem.get? p := fun p hp ↦ hv3 p hp fun ⟨w, hw, _⟩ ↦ by
    have : w17.S0.mem = [] := by decide +kernel
    rw [this] at hw
    cases hw
  refine cont c3 hc3 (hF2.atRetKeep hk hc2 hs hR hh2 ha3 hv3 (by decide +kernel) (by decide +kernel) fun r hr ↦ ?_)
    (w1.of_agree fun i hi ↦ hno _ (hR.own _ he i (Nat.lt_of_lt_of_le hi (show 8 ≤ 12 by decide))))
    (w2.of_agree fun i hi ↦ hno _ (hR.own _ hsl i hi))
    (w3.of_agree fun i hi ↦ hno _ (by rw [addr_add]; exact hR.own _ he (8 + i) (by show 8 + i < 12; omega)))
  have hreg : w0.S0.reg r = some (.reg r) := by cases r <;> first | (cases hr; done) | rfl
  exact (hd.saved r hr).trans (ha.reg hh.1 hreg)

end

end

end ProverAsm.Runtime.Worker.Once
