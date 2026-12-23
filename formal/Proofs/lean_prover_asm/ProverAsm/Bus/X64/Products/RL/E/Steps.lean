module

public import ProverAsm.Bus.X64.Products.RL.E.WalksA
public import ProverAsm.Bus.X64.Products.RL.E.WalksB

/-!
# `gkr::prove_products_with`: `RL`'s part e, its steps

`PR` carried with part e's own facts `XE` (`E.Step`: the blocks it holds, which part f frees) along
the walks that write only the stack and `IN_TASK`'s byte (`RL.rl_walkR` over `WalksA`'s `stackOk`
checks, the ghosts of the trees' groups' blocks kept by its `glOk` checks): after `TOPOLOGY`'s initialization (`ti0`, `ti 8535`, `ti 8539`), from the tags cleared to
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

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At a cut `i` of part e: `Base` and `PR` with part e's facts there (`xeAt`). -/
abbrev PE (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (xeAt T sc (Blk σ0 m0 T pool wp cell sc a) i) g d

/-- At cut `c` of part e. -/
abbrev AtE (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (c : Cut2) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c (PE rt σ0 m0 T pool wp cell dtpoff sc a c.i) g st

/-- A walk of part e that writes only the stack, between cuts both with the slots' block or both
without (neither `pm`): `rl_walkR` with `xeAt` carried (`xeAt_carry`, the ghosts `eKeep` keeps by
`glOk`). -/
theorem e_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B) (hi : A.i ≠ 7714)
    (hsl : ∀ B ∈ Bs, B.i ≠ 7714 ∧ slotCut B.i = slotCut A.i)
    {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 A st)
    (hok : stackOk A Bs (run code jumpTargets stopsE A.i A.S) = true)
    (hgl : glOk eKeep A Bs [] (fun _ => {}) (run code jumpTargets stopsE A.i A.S) = true) :
    Eventually (step1 Host.exe) (fun st' => ∃ B ∈ Bs, AtE k rt S σ0 T pool wp cell dtpoff sc a m0 B st')
      st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE A.i A.S with
  | none => rw [hw] at hok; cases hok
  | some lv =>
    rw [hw] at hok hgl
    exact rl_walkR hp hpre hS hAp hBs hA hw hok (fun _ h => absurd h List.not_mem_nil)
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun _ hlf B hB hst _ _ _ _ hg _ hcl hx => xeAt_carry hi (hsl B hB).1 (hsl B hB).2 hg
        (fun _ hj => gOf_keep (glOk_at hgl hlf hB hst hj)) hcl (fun _ h => h) hx)
      (fun h => absurd rfl h) (fun B hB _ g' h => .done _ ⟨B, hB, g', h⟩)
      (fun _ _ _ _ hC => absurd hC List.not_mem_nil) (fun _ _ _ hn => absurd hn List.not_mem_nil)

/-- **`tq → zs`, `pm` or a stop**: `TOPOLOGY` ready, the slots' count; with no slot the tags'
setup (`XS` with no block: the count and the capacity `0`), else `posix_memalign(672(%rsp), 128,
384 n)` (`rl_posixMemalign`; `XP`: on success the block its status and its word at 672 name joins
the blocks part e holds), its overflow a stop. -/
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
    have hcr := crTq
    have hgl := glTq
    have hlb := lbTq
    have hsl := slTq
    rw [hw] at hok hcr hgl hlb hsl
    simp only [Bool.and_eq_true] at hsl
    obtain ⟨⟨⟨⟨⟨⟨h8, h3⟩, hz⟩, hmx⟩, h3p⟩, hzp⟩, hmp⟩ := hsl
    refine rl_walkR hp hpre hS tq_plain (by simp [zs_plain]) hA hw hok eStops_sub
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun lf hlf B hB hst hc _ _ _ hg _ hcl hx => ?_) (fun _ _ h => .inr (.inr h))
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (.inl ⟨g', h⟩))
      ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
    · /- no slot: the tags' setup with no block -/
      simp only [List.mem_singleton] at hB
      subst hB
      have hpz : atN zs.i lf.stop = true := by rw [hst]; simp [atN]
      have hz' : (cZero sN).eval (tq.envAt k g st.data) = true := mem_of_allOf hc (cdOk_leaf hz hlf hpz)
      have hm' : (cMax sN).eval (tq.envAt k g st.data) = false := mem_of_allOf hc (cdOk_leaf hmx hlf hpz)
      rw [xeAt_E (i := tq.i) (by decide) (by decide)] at hx
      rw [xeAt_S (i := zs.i) (by decide) (by decide)]
      refine xs_of_xe ?_ ?_ (xe_carry hg (fun _ hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst hj))
        hcl (fun _ h => h) hx)
      · rw [gOf_some (lkOk_leaf h8 hlf hpz)]; rfl
      · rw [gOf_some (lkOk_leaf h3 hlf hpz)]; exact cZero_true hz' hm'
    rintro lf hlf lb C hC hs he st1 ⟨hm, hc, hpc⟩
    simp only [List.mem_singleton] at hC
    subst hC
    rw [hs] at hpc
    have hlb' : lb = "posix_memalign" := lbOk_leaf hlb hlf hs
    subst hlb'
    obtain ⟨hkeys, hres, hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
    have hex : ∀ j, rlKeep j = true → (exOf (callee pm.i).res (callee pm.i).resM).contains j = false :=
      fun j hj => Bool.eq_false_iff.mpr fun h => by
        have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp h, hj⟩
        rw [hexf] at this; cases this
    have hrsi : ∃ j, 3 ≤ j ∧ (reg st1.data .rsi).toNat = 2 ^ j :=
      ⟨7, by decide, by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .lit 128) (by simp))]; rfl⟩
    have hpc' : callN pm.i lf.stop = true := by rw [hs]; simp [callN]
    have hz' : (cZero sN).eval (tq.envAt k g st.data) = false := mem_of_allOf hc (cdOk_leaf hzp hlf hpc')
    have hm' : (cMax sN).eval (tq.envAt k g st.data) = false := mem_of_allOf hc (cdOk_leaf hmp hlf hpc')
    have hrdx : (reg st1.data .rdx).toNat = 384 * (sN.eval (tq.envAt k g st.data)).toNat := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (hregs (.rdx, r384 sN) (by simp))]
      exact r384_eval hm'
    have hrdi : reg st1.data .rdi = (tq.envAt k g st.data).base 8 + BitVec.ofNat 64 672 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (hregs (.rdi, .ptr 8 672) (by simp))]; rfl
    refine Eventually.mono (rl_posixMemalign hpre hS hSr hpm tq_plain (by decide) pm_plain hA hm hrsp rfl hpc
      (o := 672) (by decide) he hp26 hkeys hres (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj))
      (fun j hj => hex j (rlKeep_PRG hj)) hlim (hregs (.rdi, .ptr 8 672) (by simp)) hrsi
      (X' := xeAt T sc (Blk σ0 m0 T pool wp cell sc a) pm.i) fun σ σ' st2 _ hx hcl hout => ?_)
      fun s h => .inr (.inl ⟨_, h⟩)
    rw [xeAt_E (i := tq.i) (by decide) (by decide)] at hx
    rw [xeAt_P (i := pm.i) (by decide)]
    obtain ⟨cap, hcap, ho⟩ := hx
    have hgk : ∀ j, rlKeep j = true → gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S)
        (callee pm.i).res (callee pm.i).resM (tq.envAt k g st.data) st2.data j = g j :=
      fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
    have hgg : ∀ j, glKeep j = true → gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S)
        (callee pm.i).res (callee pm.i).resM (tq.envAt k g st.data) st2.data j = g j :=
      fun j hj => have h := glOk_call hgl hlf (List.mem_singleton_self _) hs hj; gC_keep h.1 h.2
    have g6 : gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S) (callee pm.i).res
        (callee pm.i).resM (tq.envAt k g st.data) st2.data 1406 = reg st2.data .rax := rfl
    refine ⟨cap, caps_carry hgg hcap, ?_⟩
    rw [eBlocks_carry hgk hgg]
    rcases hout with ⟨q, hrax, hwq, hlv, hld, hblk⟩ | ⟨hrax, hlv⟩
    · have g7 : gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S) (callee pm.i).res
          (callee pm.i).resM (tq.envAt k g st.data) st2.data 1407 = q := by
        show word st2.data.dmem ((tq.envAt k g st.data).base 8 + BitVec.ofNat 64 672) = q
        rw [← hrdi, word_of_usizeAt (usizeAt_of_wordAt hwq q.isLt)]
        simp
      have g3 : gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S) (callee pm.i).res
          (callee pm.i).resM (tq.envAt k g st.data) st2.data 1403 = sN.eval (tq.envAt k g st.data) :=
        gC_some (lkOk_leaf h3p hlf hpc') rfl
      have hn : 0 < (reg st1.data .rdx).toNat := by
        have := cZero_false hz' hm'
        rw [hrdx]; omega
      have hp : pBlk (gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S) (callee pm.i).res
          (callee pm.i).resM (tq.envAt k g st.data) st2.data) = [(q, (reg st1.data .rdx).toNat)] := by
        unfold pBlk
        rw [g6]
        split
        · rw [g7, g3, hrdx]
        · exact absurd hrax ‹_›
      rw [hp]
      exact ho.alloc (q := (q, (reg st1.data .rdx).toNat)) hn (hblk hn) hcl hlv hld fun b hb _ => hb
    · have hp : pBlk (gC (σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm lf.S) (callee pm.i).res
          (callee pm.i).resM (tq.envAt k g st.data) st2.data) = [] := by
        unfold pBlk
        rw [g6]
        split
        · exact absurd ‹_› hrax
        · rfl
      rw [hp, List.nil_append]
      exact ho.keep hcl fun b hb => by rw [hlv]; exact hb

/-- **`pm → zs` or a stop**: after `posix_memalign`, its failure `handle_alloc_error`'s stop; on
success the block (1407) at the tags' setup, its capacity (1408) the count (1403). -/
theorem pm_zs (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 pm st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zs st' ∨ AtStop st')
      st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE pm.i pm.S with
  | none => have := wePm; rw [hw] at this; cases this
  | some lv =>
    have hok := wePm
    have hgl := glPm
    have hsl := slPm
    rw [hw] at hok hgl hsl
    simp only [Bool.and_eq_true] at hsl
    obtain ⟨⟨⟨h8, h3⟩, h7⟩, hst0⟩ := hsl
    refine rl_walkR hp hpre hS pm_plain (by simp [zs_plain]) hA hw hok eStops_sub
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun lf hlf B hB hst hc _ _ _ hg _ hcl hx => ?_) (fun _ _ h => .inr h)
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (.inl ⟨g', h⟩))
      (fun _ _ _ _ hC => absurd hC List.not_mem_nil) (fun _ _ _ hn => absurd hn List.not_mem_nil)
    simp only [List.mem_singleton] at hB
    subst hB
    have hpz : atN zs.i lf.stop = true := by rw [hst]; simp [atN]
    have hs0 : (g 1406).setWidth 32 = 0 := cSt_false (mem_of_allOf hc (cdOk_leaf hst0 hlf hpz))
    rw [xeAt_P (i := pm.i) (by decide)] at hx
    rw [xeAt_S (i := zs.i) (by decide) (by decide)]
    obtain ⟨cap, hcap, ho⟩ := hx
    have hgl' : ∀ j, glKeep j = true → gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) j = g j :=
      fun _ hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst hj)
    have e8 : gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) 1408 = g 1403 := gOf_some (lkOk_leaf h8 hlf hpz)
    have e3 : gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) 1403 = g 1403 := gOf_keep (lkOk_leaf h3 hlf hpz)
    have e7 : gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) 1407 = g 1407 := gOf_keep (lkOk_leaf h7 hlf hpz)
    refine ⟨cap, caps_carry hgl' hcap, e8.trans e3.symm, ?_⟩
    rw [eBlocks_carry hg hgl', e8, e7]
    have hp : pBlk g = [(g 1407, 384 * (g 1403).toNat)] := by
      unfold pBlk
      split
      · rfl
      · exact absurd hs0 ‹_›
    rw [hp] at ho
    have ho' := ho.keep hcl fun _ h => h
    by_cases h0 : g 1403 = 0
    · rw [vblk_zero h0, List.nil_append]
      exact ho'.mono (fun b hb => List.mem_cons_of_mem _ hb) (List.nodup_cons.mp ho'.nodup).2
    · rw [vblk_ne h0]
      exact ho'

/-- **`j969` to the teardown, `free` of the slots' block, or the reduction**: `IN_TASK` cleared; with
no slot the teardown (`XE`: the capacity `0`, no block), else `free` (`rl_free`: the block part e
holds, `XS`, given back) to it, or the slots' reduction (`rd`), left to `hrd`. -/
theorem j969_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {st : MachineState}
    {R : MachineState → Prop} (hR : ∀ s, AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (cutF 8350) s ∨ AtStop s → R s)
    {g : Nat → BitVec 64}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j969 (PE rt σ0 m0 T pool wp cell dtpoff sc a j969.i) g st)
    (hrd : ∀ lf ∈ (run code jumpTargets stopsE j969.i j969.S).getD [], lf.stop = .at rd.i →
      ∀ st', lf.Holds (j969.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  cases hw : run code jumpTargets stopsE j969.i j969.S with
  | none => have := weJ969; rw [hw] at this; cases this
  | some lv =>
    have hok := weJ969
    have hcr := crJ969
    have hlb := lbJ969
    have hgl := glJ969
    have hsl := slJ969
    rw [hw] at hok hcr hlb hgl hsl
    rw [hw, Option.getD_some] at hrd
    simp only [Bool.and_eq_true] at hsl
    obtain ⟨hc0, hc1⟩ := hsl
    have hxe : ∀ {σ g' d'}, XS T sc (Blk σ0 m0 T pool wp cell sc a) σ g' d' → g' 1408 = 0 →
        XE T sc (Blk σ0 m0 T pool wp cell sc a) σ g' d' := fun ⟨cap, hcap, _, ho⟩ h0 =>
      ⟨cap, hcap, by rw [vblk_zero h0, List.nil_append] at ho; exact ho⟩
    refine rl_walkR hp hpre hS j969_plain (by simp [cutF_plain]) hA hw hok eStops_sub
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun lf hlf B hB hst hc _ _ _ hg _ hcl hx => ?_) (fun _ _ h => hR _ (.inr h))
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (hR _ (.inl ⟨g', h⟩)))
      ?_ (fun lf hlf n hn hst st' h => by
        simp only [List.mem_singleton] at hn; subst hn; exact hrd lf hlf hst st' h)
    · /- no block: the teardown -/
      simp only [List.mem_singleton] at hB
      subst hB
      have hpz : atN 8350 lf.stop = true := by rw [hst]; rfl
      have h0 : g 1408 = 0 := cCap_true (mem_of_allOf hc (cdOk_leaf hc0 hlf hpz))
      rw [xeAt_S (i := j969.i) (by decide) (by decide)] at hx
      rw [xeAt_E (i := (cutF 8350).i) (by decide) (by decide)]
      exact xe_carry hg (fun _ hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst (eKeep_gl hj)))
        hcl (fun _ h => h) (hxe hx h0)
    rintro lf hlf lb C hC hs he st1 ⟨hm, hc, hpc⟩
    simp only [List.mem_singleton] at hC
    subst hC
    rw [hs] at hpc
    obtain ⟨hkeys, hres, hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
    have hex : ∀ j, rlKeep j = true → (exOf (callee (cutF 8350).i).res (callee (cutF 8350).i).resM).contains j = false :=
      fun j hj => Bool.eq_false_iff.mpr fun h => by
        have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp h, hj⟩
        rw [hexf] at this; cases this
    have hpc' : callN 8350 lf.stop = true := by rw [hs]; rfl
    have h0 : g 1408 ≠ 0 := cCap_false (mem_of_allOf hc (cdOk_leaf hc1 hlf hpc'))
    have hrdi : reg st1.data .rdi = g 1407 := hm.regs .rdi _ (hregs (.rdi, .var 1407) (by simp))
    have hv : vblk 384 (g 1408) (g 1407) = [(g 1407, 384 * (g 1408).toNat)] := vblk_ne h0
    refine Eventually.mono (rl_free hpre hS hSr hfree j969_plain (by decide) cutF_plain hA hm hrsp
      (lbOk_leaf hlb hlf hs) hpc he hp26 hkeys hres (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj))
      (fun j hj => hex j (rlKeep_PRG hj)) (fun q hq => hlim q (List.mem_append_left _ hq))
      (n := 384 * (g 1408).toNat)
      (X' := xeAt T sc (Blk σ0 m0 T pool wp cell sc a) (cutF 8350).i) (fun σ _ hx _ => ?_)
      fun σ σ' st2 _ hx hlv hcl => ?_) fun s h => hR _ (.inl ⟨_, h⟩)
    · /- the block part e holds -/
      rw [xeAt_S (i := j969.i) (by decide) (by decide)] at hx
      obtain ⟨cap, -, -, ho⟩ := hx
      rw [hv] at ho
      rw [hrdi]
      exact ⟨(ho.live _ (List.mem_cons_self ..)).1, (ho.live _ (List.mem_cons_self ..)).2,
        ho.noLine.keep (fun _ _ _ _ => rfl) fun b hb => by
          rw [List.mem_singleton.mp hb]; exact List.mem_cons_self ..⟩
    · /- given back: `XE` -/
      rw [xeAt_S (i := j969.i) (by decide) (by decide)] at hx
      rw [xeAt_E (i := (cutF 8350).i) (by decide) (by decide)]
      obtain ⟨cap, hcap, -, ho⟩ := hx
      rw [hv] at ho
      have hgk : ∀ j, rlKeep j = true → gC (σOf (exOf (callee (cutF 8350).i).res (callee (cutF 8350).i).resM)
          j969 (cutF 8350) lf.S) (callee (cutF 8350).i).res (callee (cutF 8350).i).resM
          (j969.envAt k g st.data) st2.data j = g j :=
        fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
      have hgg : ∀ j, glKeep j = true → gC (σOf (exOf (callee (cutF 8350).i).res (callee (cutF 8350).i).resM)
          j969 (cutF 8350) lf.S) (callee (cutF 8350).i).res (callee (cutF 8350).i).resM
          (j969.envAt k g st.data) st2.data j = g j :=
        fun j hj => have h := glOk_call hgl hlf (List.mem_singleton_self _) hs (eKeep_gl hj); gC_keep h.1 h.2
      refine ⟨cap, caps_carry hgg hcap, ?_⟩
      rw [eBlocks_carry hgk hgg]
      rw [hrdi] at hlv
      rcases hlv with hlv | hlv
      · have ho' := ho.keep hcl fun b hb => by rw [hlv]; exact hb
        exact ho'.mono (fun b hb => List.mem_cons_of_mem _ hb) (List.nodup_cons.mp ho'.nodup).2
      · have := ho.free (List.mem_cons_self ..) hcl hlv
        rwa [List.singleton_append, List.erase_cons_head] at this

/-- **`ti0 → tq`**: after `TOPOLOGY`'s initialization, `TOPOLOGY` ready. -/
theorem ti0_tq (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 ti0 st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 tq) st :=
  Eventually.mono (e_walk hp hpre hS ti0_plain (by simp [tq_plain]) (by decide) (by decide) hA soTi0 glTi0) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`ti 8535 → c944`**: after `TOPOLOGY`'s initialization in the dispatch. -/
theorem ti8535_c944 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (ti 8535) st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c944) st :=
  Eventually.mono (e_walk hp hpre hS (ti_plain 8535) (by simp [c944_plain]) (by decide) (by decide) hA soTi8535 glTi8535) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`ti 8539 → c947`**: after `POOL`'s initialization. -/
theorem ti8539_c947 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (ti 8539) st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c947) st :=
  Eventually.mono (e_walk hp hpre hS (ti_plain 8539) (by simp [c947_plain]) (by decide) (by decide) hA soTi8539 glTi8539) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`zj → c944`**: the tags cleared, `IN_TASK` set; `TOPOLOGY` ready (its setup's call never
taken). -/
theorem zj_c944 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c944) st :=
  Eventually.mono (e_walk hp hpre hS zj_plain (by simp [c944_plain]) (by decide) (by decide) hA soZj glZj) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_singleton] at hB; subst hB; exact h

/-- **`c944 → c967` or `c947`**: one chunk or one thread, else `POOL` ready (its setup's call never
taken). -/
theorem c944_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c944 st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c967 st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c947 st') st :=
  Eventually.mono (e_walk hp hpre hS c944_plain (by simp [c967_plain, c947_plain]) (by decide) (by decide) hA soC944 glC944)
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
  Eventually.mono (e_walk hp hpre hS sf_plain (by simp [sl_plain, cutF_plain]) (by decide) (by decide) hA soSf glSf) fun _ ⟨_, hB, h⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact .inl h
    · exact .inr h

end

end

end ProverAsm.Bus.X64.Products.RL.E
