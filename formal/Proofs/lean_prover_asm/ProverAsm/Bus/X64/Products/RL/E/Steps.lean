module

public import ProverAsm.Bus.X64.Products.RL.E.WalksA

/-!
# `gkr::prove_products_with`: `RL`'s part e, its steps

`PR` carried with part e's own facts `XE` (the `SplitEq`'s tables live, which part f frees) along
the walks that write only the stack and `IN_TASK`'s byte (`RL.rl_walk` over `WalksA`'s `stackOk`
checks): after `TOPOLOGY`'s initialization (`ti0`, `ti 8535`, `ti 8539`), from the tags cleared to
`IN_TASK` set (`zj`) and on to `POOL` (`c944`), the `OnceLock` setups' calls never taken, and from the
serial fold's closure's return (`sf`) to the next chunk or the teardown.
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Part e's own facts: the `SplitEq`'s tables live. -/
def XE (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64) (_d : MachineData) : Prop :=
  SplitEqLive bk σ g ∧ TreesLive bk σ g

theorem xe_carry {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j, rlKeep j = true → g' j = g j) (h : XE bk σ g d) : XE bk σ g' d' :=
  ⟨h.1.carry (fun j h1 h2 => hg j (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)),
   h.2.carry (fun j h1 h2 => hg j (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega))⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At a cut of part e: `Base` and `PR` with `XE`. -/
abbrev PE (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XE (Blk σ0 m0 T pool wp cell sc a)) g d

/-- At cut `c` of part e. -/
abbrev AtE (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (c : Cut2) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c (PE rt σ0 m0 T pool wp cell dtpoff sc a) g st

/-- A walk of part e that writes only the stack: `rl_walk` with `XE` carried. -/
theorem e_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 A st)
    (hok : stackOk A Bs (run code jumpTargets stopsE A.i A.S) = true) :
    Eventually (step1 Host.exe) (fun st' => ∃ B ∈ Bs, AtE k rt S σ0 T pool wp cell dtpoff sc a m0 B st')
      st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE A.i A.S with
  | none => rw [hw] at hok; cases hok
  | some lv =>
    rw [hw] at hok
    exact Eventually.mono (rl_walk hp hpre hS hAp hBs hA hw hok
      (fun _ _ _ hg _ hx => xe_carry hg hx)) fun _ ⟨B, hB, g', h⟩ => ⟨B, hB, g', h⟩

/-- **`tq → zs`, `pm` or a stop**: `TOPOLOGY` ready, the slots' count; with no slot the tags'
setup, else `posix_memalign(672(%rsp), 128, 384 n)` (`PR.rtCall` through `rl_call`, the out word on
the stack given by `NoGift`), its overflow a stop. -/
theorem tq_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {st : MachineState}
    (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 tq st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zs st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 pm st' ∨ AtStop st') st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE tq.i tq.S with
  | none => have := weTq; rw [hw] at this; cases this
  | some lv =>
    have hok := weTq
    rw [hw] at hok
    have hcr := crTq
    rw [hw] at hcr
    refine rl_walkR hp hpre hS tq_plain (by simp [zs_plain]) hA hw hok eStops_sub (X' := fun _ => XE (Blk σ0 m0 T pool wp cell sc a))
      (fun _ _ _ _ _ _ _ _ _ hg _ _ hx => xe_carry hg hx) (fun _ _ h => .inr (.inr h))
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (.inl ⟨g', h⟩))
      ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
    rintro lf hlf lb C hC hs he st1 ⟨hm, -, hpc⟩
    simp only [List.mem_singleton] at hC
    subst hC
    rw [hs] at hpc
    have hlb : lb = "posix_memalign" := by
      have h0 := lbTq
      rw [hw, Option.getD_some] at h0
      have h := List.all_eq_true.mp h0 lf hlf
      simpa [hs] using h
    subst hlb
    obtain ⟨hkeys, hres, hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
    have hex : ∀ j, rlKeep j = true → (exOf (callee pm.i).res (callee pm.i).resM).contains j = false :=
      fun j hj => Bool.eq_false_iff.mpr fun h => by
        have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp h, hj⟩
        rw [hexf] at this; cases this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hr := E.rsp_call tq_plain.std hm hrsp
    have he8 : (tq.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
      show (tq.regions g)[8]? = _
      rw [tq_plain.std.region g (by omega)]; rfl
    have hnw8 : (g 24).toNat + 3072 ≤ 2 ^ 64 := hA.wf.noWrap 8 _ _ he8
    have hb672 : (g 24 + BitVec.ofNat 64 672).toNat = (g 24).toNat + 672 := toNat_add_ofNat _ _ (by omega)
    have hrdi : reg st1.data .rdi = g 24 + BitVec.ofNat 64 672 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (hregs (.rdi, .ptr 8 672) (by simp))]
      show (tq.envAt k g st.data).base 8 + BitVec.ofInt 64 672 = _
      rw [tq_plain.std.base (by omega)]; rfl
    have hrsi : (reg st1.data .rsi).toNat = 128 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .lit 128) (by simp))]; rfl
    refine Eventually.mono (rl_call hpre hS hSr tq_plain (by decide) pm_plain hA hm hrsp hpc he hp26 hkeys hres
      (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj)) (fun j hj => hex j (rlKeep_PRG hj)) hlim
      (X' := XE (Blk σ0 m0 T pool wp cell sc a)) fun σ hrt hx => ?_) fun s h => .inr (.inl ⟨_, h⟩)
    obtain ⟨hmap, hnw, hown, hgot⟩ := stack_out hpre hS hSr tq_plain.std hA hk1 hr hrt (o := 672) (by decide)
    refine ⟨_, _, hpm σ, ?_, fun st2 hq => ?_⟩
    · dsimp only
      rw [hrdi]
      exact ⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, ⟨7, by decide, hrsi⟩, hmap, hnw, hown, hgot,
        hm.df.trans hA.p.1.df⟩
    dsimp only at hq
    obtain ⟨⟨σ', hσ⟩, hdf⟩ := hq
    have unm : ∀ x, (st1.data.dmem.get? x).isNone → Unm m0 x := fun x h => by
      unfold Unm
      cases h0 : m0.dmem.get? x
      · rfl
      · have := hk0 x (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    have hX : ∀ {G : BitVec 64 → Prop}, RtPost rt Sr σ σ' G st1.data st2.data → KeepsLive σ σ' →
        XE (Blk σ0 m0 T pool wp cell sc a) σ' (gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S) (callee pm.i).res
          (callee pm.i).resM (tq.envAt k g st.data) st2.data) st2.data := fun _ hkl =>
      xe_carry (d := st.data) (fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj))
        ⟨SplitEqLive.rtCall hx.1 hkl, TreesLive.rtCall hx.2 hkl⟩
    rcases hσ with ⟨-, q, hpost, hng, -, -, -, hlive⟩ | ⟨-, hpost, hlive⟩
    · have hkl : KeepsLive σ σ' := fun b hb => by rw [hlive]; exact List.mem_cons_of_mem _ hb
      refine ⟨σ', InRange (reg st1.data .rdi) 8, fun _ => True, hpost, fun x hx => ?_,
        fun x _ ho => (hng x ho).elim (hrt.2.2 x) fun h => .inl (.inr (.inl (unm x h))),
        fun b hb _ => hkl b hb, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf, fun _ => hX hpost hkl⟩
      rw [hrdi, inRange_iff (by rw [hb672]; omega), hb672] at hx
      exact ⟨(8, 672, 680), by decide, g 24, 3072, he8, by dsimp only; omega, by dsimp only; omega⟩
    · have hkl : KeepsLive σ σ' := fun b hb => by rw [hlive]; exact hb
      exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
        fun b hb _ => hkl b hb, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf, fun _ => hX hpost hkl⟩

/-- **`ti0 → tq`**: after `TOPOLOGY`'s initialization, `TOPOLOGY` ready. -/
theorem ti0_tq (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 ti0 st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 tq) st :=
  Eventually.mono (e_walk hp hpre hS ti0_plain (by simp [tq_plain]) hA soTi0) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`ti 8535 → c944`**: after `TOPOLOGY`'s initialization in the dispatch. -/
theorem ti8535_c944 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (ti 8535) st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c944) st :=
  Eventually.mono (e_walk hp hpre hS (ti_plain 8535) (by simp [c944_plain]) hA soTi8535) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`ti 8539 → c947`**: after `POOL`'s initialization. -/
theorem ti8539_c947 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (ti 8539) st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c947) st :=
  Eventually.mono (e_walk hp hpre hS (ti_plain 8539) (by simp [c947_plain]) hA soTi8539) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`zj → c944`**: the tags cleared, `IN_TASK` set; `TOPOLOGY` ready (its setup's call never
taken). -/
theorem zj_c944 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c944) st :=
  Eventually.mono (e_walk hp hpre hS zj_plain (by simp [c944_plain]) hA soZj) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`c944 → c967` or `c947`**: one chunk or one thread, else `POOL` ready (its setup's call never
taken). -/
theorem c944_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c944 st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c967 st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c947 st') st :=
  Eventually.mono (e_walk hp hpre hS c944_plain (by simp [c967_plain, c947_plain]) hA soC944)
    fun _ ⟨_, hB, h⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact .inl h
      · exact .inr h

/-- **`sf → sl` or the teardown**: after the serial fold's closure, the next chunk or part f. -/
theorem sf_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 sf st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 sl st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (cutF 8350) st') st :=
  Eventually.mono (e_walk hp hpre hS sf_plain (by simp [sl_plain, cutF_plain]) hA soSf) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact .inl h
    · exact .inr h

end

end

end ProverAsm.Bus.X64.Products.RL.E
