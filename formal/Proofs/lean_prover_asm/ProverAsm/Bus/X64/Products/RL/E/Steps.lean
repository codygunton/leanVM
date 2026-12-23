module

public import ProverAsm.Bus.X64.Products.RL.E.WalksA
public import ProverAsm.Bus.X64.Products.RL.E.WalksB
public import ProverAsm.Bus.X64.Products.RL.E.Tags
public import ProverAsm.Bus.X64.Products.RL.E.Job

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

/-- A walk of part e that writes only the stack, between cuts both with the slots' block or both
without (neither `pm`): `rl_walkR` with `xeAt` carried (`xeAt_carry`, the ghosts `eKeep` keeps by
`glOk`). -/
theorem e_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B) (hi : A.i ≠ 7714)
    (hsl : ∀ B ∈ Bs, B.i ≠ 7714 ∧ slotCut B.i = slotCut A.i ∧ zFree B.i = true)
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
      (fun _ hlf B hB hst _ _ _ _ hg _ hcl hx => xeAt_carry hi (hsl B hB).1 (hsl B hB).2.1 (hsl B hB).2.2 hg
        (fun _ hj => gOf_keep (glOk_at hgl hlf hB hst hj)) hcl (fun _ h => h) hx)
      (fun h => absurd rfl h) (fun B hB _ g' h => .done _ ⟨B, hB, g', h⟩)
      (fun _ _ _ _ hC => absurd hC List.not_mem_nil) (fun _ _ _ hn => absurd hn List.not_mem_nil)

omit [Host] in
/-- `s` above `slotsMax`. -/
theorem cMax_true [Kraken.Labels] {env : Env} {s : Sym} (h : (cMax s).eval env = true) :
    slotsMax < (s.eval env).toNat := by
  have hb : (BitVec.ofNat 64 slotsMax).toNat = slotsMax := rfl
  simp only [cMax, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.and_eq_true, Bool.not_eq_true',
    BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  rw [hb] at h1
  have : (s.eval env).toNat ≠ slotsMax := fun e => h2 (BitVec.eq_of_toNat_eq (by rw [e, hb]))
  omega

/-- **`tq → zs` or `pm`**: `TOPOLOGY` ready, the slots' count; with no slot the tags'
setup (`XS` with no block: the count and the capacity `0`), else `posix_memalign(672(%rsp), 128,
384 n)` (`rl_posixMemalign`; `XP`: on success the block its status and its word at 672 name joins
the blocks part e holds). The overflow's stop (`handle_error` from 7704, `ovTq`: the count above
`slotsMax`) is refuted by the threads' bound `hT` (the count is `T`, `sN_T`). -/
theorem tq_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr)
    -- ← the pool's setup (`TopologyAt`, lane B's decision 14(c) change), kind (b)
    (hT : T < 2 ^ 32) {st : MachineState}
    (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 tq st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zs st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 pm st') st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE tq.i tq.S with
  | none => have := weTq; rw [hw] at this; cases this
  | some lv =>
    have hok := weTq
    have hcr := crTq
    have hgl := glTq
    have hlb := lbTq
    have hsl := slTq
    have hov := ovTq
    rw [hw] at hok hcr hgl hlb hsl hov
    simp only [Bool.and_eq_true] at hsl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h8, h3⟩, hz⟩, hmx⟩, h3p⟩, hzp⟩, hmp⟩, h4⟩, h5⟩, h4p⟩, h5p⟩ := hsl
    refine rl_walkRc hp hpre hS tq_plain (by simp [zs_plain]) hA hw hok eStops_sub
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun lf hlf B hB hst hc _ _ _ hg _ hcl hx => ?_) (fun lf hlf n hn hst hc _ _ => ?_)
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (.inl ⟨g', h⟩))
      ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
    swap
    · /- the overflow: the count `T` above `slotsMax` -/
      have hat : atStopE lf.stop = true := by rw [hst]; exact List.contains_iff_mem.mpr hn
      have hgt := cMax_true (mem_of_allOf hc (cdOk_leaf hov hlf hat))
      rw [sN_T tq_plain.std hA] at hgt
      have : slotsMax = 24019198012642645 := rfl
      omega
    · /- no slot: the tags' setup with no block -/
      simp only [List.mem_singleton] at hB
      subst hB
      have hpz : atN zs.i lf.stop = true := by rw [hst]; simp [atN]
      have hz' : (cZero sN).eval (tq.envAt k g st.data) = true := mem_of_allOf hc (cdOk_leaf hz hlf hpz)
      have hm' : (cMax sN).eval (tq.envAt k g st.data) = false := mem_of_allOf hc (cdOk_leaf hmx hlf hpz)
      rw [xeAt_E (i := tq.i) (by decide) (by decide)] at hx
      rw [xeAt_S (i := zs.i) (by decide) (by decide)]
      have hzs : ZS (gOf (σOf [] tq zs lf.S) (tq.envAt k g st.data)) := zs_of (gOf_some (lkOk_leaf h3 hlf hpz)) (gOf_some (lkOk_leaf h4 hlf hpz))
        (gOf_some (lkOk_leaf h5 hlf hpz))
      refine ⟨xs_of_xe ?_ ?_ hzs ?_ (xe_carry hg (fun _ hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst hj))
        hcl (fun _ h => h) hx), zInv_zs.mpr hzs⟩
      · rw [gOf_some (lkOk_leaf h8 hlf hpz)]; rfl
      · rw [gOf_some (lkOk_leaf h3 hlf hpz)]; exact cZero_true hz' hm'
      · rw [gOf_some (lkOk_leaf h3 hlf hpz)]; exact sN_T tq_plain.std hA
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
      fun s h => .inr ⟨_, h⟩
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
    have hzs : ∀ j, j = 1403 ∨ j = 1404 ∨ j = 1405 →
        (exOf (callee pm.i).res (callee pm.i).resM).contains j = false := by
      rintro j (rfl | rfl | rfl) <;> decide
    refine ⟨⟨cap, caps_carry hgg hcap, ?_⟩, zs_of (gC_some (lkOk_leaf h3p hlf hpc') (hzs _ (.inl rfl)))
      (gC_some (lkOk_leaf h4p hlf hpc') (hzs _ (.inr (.inl rfl))))
      (gC_some (lkOk_leaf h5p hlf hpc') (hzs _ (.inr (.inr rfl)))),
      by rw [gC_some (lkOk_leaf h3p hlf hpc') (hzs _ (.inl rfl))]; exact sN_T tq_plain.std hA⟩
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
    obtain ⟨⟨⟨⟨⟨h8, h3⟩, h7⟩, hst0⟩, h4⟩, h5⟩ := hsl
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
    obtain ⟨⟨cap, hcap, ho⟩, hzs, hT⟩ := hx
    have hgl' : ∀ j, glKeep j = true → gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) j = g j :=
      fun _ hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst hj)
    have e8 : gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) 1408 = g 1403 := gOf_some (lkOk_leaf h8 hlf hpz)
    have e3 : gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) 1403 = g 1403 := gOf_keep (lkOk_leaf h3 hlf hpz)
    have e7 : gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data) 1407 = g 1407 := gOf_keep (lkOk_leaf h7 hlf hpz)
    have hzs' : ZS (gOf (σOf [] pm zs lf.S) (pm.envAt k g st.data)) := by
      unfold ZS
      rw [e3, gOf_keep (lkOk_leaf h4 hlf hpz), gOf_keep (lkOk_leaf h5 hlf hpz)]
      exact hzs
    refine ⟨⟨cap, caps_carry hgl' hcap, e8.trans e3.symm, hzs', by rw [e3]; exact hT, ?_⟩, zInv_zs.mpr hzs'⟩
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

/-- **`c975` to the teardown or `free` of the slots' block**: with the capacity `0` the teardown
(`XE`: no block), else `free` (`rl_free`: the block part e holds, `XS`, given back) to it. -/
theorem c975_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {st : MachineState}
    (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c975 st) :
    Eventually (step1 Host.exe) (fun s => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (cutF 8350) s ∨ AtStop s)
      st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE c975.i c975.S with
  | none => have := weC975; rw [hw] at this; cases this
  | some lv =>
    have hok := weC975
    have hcr := crC975
    have hlb := lbC975
    have hgl := glC975
    have hsl := slC975
    rw [hw] at hok hcr hlb hgl hsl
    simp only [Bool.and_eq_true] at hsl
    obtain ⟨hc0, hc1⟩ := hsl
    have hxe : ∀ {σ g' d'}, XS T sc (Blk σ0 m0 T pool wp cell sc a) σ g' d' → g' 1408 = 0 →
        XE T sc (Blk σ0 m0 T pool wp cell sc a) σ g' d' := fun ⟨cap, hcap, _, _, _, ho⟩ h0 =>
      ⟨cap, hcap, by rw [vblk_zero h0, List.nil_append] at ho; exact ho⟩
    refine rl_walkR hp hpre hS c975_plain (by simp [cutF_plain]) hA hw hok (fun _ h => absurd h List.not_mem_nil)
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun lf hlf B hB hst hc _ _ _ hg _ hcl hx => ?_) (fun _ _ h => .inr h)
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (.inl ⟨g', h⟩))
      ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
    · /- no block: the teardown -/
      simp only [List.mem_singleton] at hB
      subst hB
      have hpz : atN 8350 lf.stop = true := by rw [hst]; rfl
      have h0 : g 1408 = 0 := cCap_true (mem_of_allOf hc (cdOk_leaf hc0 hlf hpz))
      rw [xeAt_S0 (i := c975.i) (by decide) (by decide) (by decide)] at hx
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
    refine Eventually.mono (rl_free hpre hS hSr hfree c975_plain (by decide) cutF_plain hA hm hrsp
      (lbOk_leaf hlb hlf hs) hpc he hp26 hkeys hres (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj))
      (fun j hj => hex j (rlKeep_PRG hj)) (fun q hq => hlim q (List.mem_append_left _ hq))
      (n := 384 * (g 1408).toNat)
      (X' := xeAt T sc (Blk σ0 m0 T pool wp cell sc a) (cutF 8350).i) (fun σ _ hx _ => ?_)
      fun σ σ' st2 _ hx hlv hcl => ?_) fun s h => .inl ⟨_, h⟩
    · /- the block part e holds -/
      rw [xeAt_S0 (i := c975.i) (by decide) (by decide) (by decide)] at hx
      obtain ⟨cap, -, -, -, -, ho⟩ := hx
      rw [hv] at ho
      rw [hrdi]
      exact ⟨(ho.live _ (List.mem_cons_self ..)).1, (ho.live _ (List.mem_cons_self ..)).2,
        ho.noLine.keep (fun _ _ _ _ => rfl) fun b hb => by
          rw [List.mem_singleton.mp hb]; exact List.mem_cons_self ..⟩
    · /- given back: `XE` -/
      rw [xeAt_S0 (i := c975.i) (by decide) (by decide) (by decide)] at hx
      rw [xeAt_E (i := (cutF 8350).i) (by decide) (by decide)]
      obtain ⟨cap, hcap, -, -, -, ho⟩ := hx
      rw [hv] at ho
      have hgk : ∀ j, rlKeep j = true → gC (σOf (exOf (callee (cutF 8350).i).res (callee (cutF 8350).i).resM)
          c975 (cutF 8350) lf.S) (callee (cutF 8350).i).res (callee (cutF 8350).i).resM
          (c975.envAt k g st.data) st2.data j = g j :=
        fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
      have hgg : ∀ j, glKeep j = true → gC (σOf (exOf (callee (cutF 8350).i).res (callee (cutF 8350).i).resM)
          c975 (cutF 8350) lf.S) (callee (cutF 8350).i).res (callee (cutF 8350).i).resM
          (c975.envAt k g st.data) st2.data j = g j :=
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

/-! ### The slots' tags -/

/-- **A walk of the tags' loops** (`zOk`): each leaf at a cut of `Bs` (`zj`, `z4` or `z1`) by `z_edge`,
the tags' facts there given by `hnext` from the leaf's edge and conditions, which also goes on from
there. -/
theorem z_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hA3 : ZCut A) {Bs : List Cut2} (hBs : ∀ B ∈ Bs, ZTgt B) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PE rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsE A.i A.S = some lv)
    (hok : zOk A Bs (some lv) = true) {R : MachineState → Prop}
    (hnext : ∀ lf ∈ lv, ∀ B ∈ Bs, lf.stop = .at B.i → zEdge A B lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds →
      (ZS g → 384 * (g 1403).toNat < 2 ^ 63 → zInv A.i g → zInv B.i (gOf (zσ A B lf.S) (A.envAt k g st.data))) ∧
      ∀ st', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
        (PE rt σ0 m0 T pool wp cell dtpoff sc a B.i) (gOf (zσ A B lf.S) (A.envAt k g st.data)) st' →
        Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' ⟨hm, hc, hpc⟩ => ?_)
  · obtain ⟨B, -, hst, -⟩ := zOk_leaf hok hlf
    rw [hst]; trivial
  · obtain ⟨B, hB, hst, he⟩ := zOk_leaf hok hlf
    rw [hst] at hpc
    obtain ⟨hz, hR⟩ := hnext lf hlf B hB hst he hc
    exact hR st' (z_edge hpre hS hA3 (hBs B hB) hA hm hpc he hz)

theorem envAt_vars {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} : (c.envAt k g d).vars = g := rfl

/- A ghost a leaf of the tags' walks sets, its value in the arithmetic's terms. -/
set_option hygiene false in
local macro "zev " l:term : tactic =>
  `(tactic| (rw [gOf_some $l]; simp only [Sym.eval, envAt_vars, sMask, s3, s384, s4, sNext, sEnd, s3x, BIN.v]))

omit [Host] in
theorem ztgt3 {B : Cut2} (h : B = zj ∨ B = z4 ∨ B = z1) : ZTgt B := by
  rcases h with rfl | rfl | rfl
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]

/-- The slots' block's ghosts (1403, 1407) along the tags' walks (`zEdge`: `eKeep`'s kept). -/
theorem zg_keep {A B : Cut2} {S : SState} (he : zEdge A B S = true) {g : Nat → BitVec 64} {d : MachineData} :
    gOf (zσ A B S) (A.envAt k g d) 1403 = g 1403 ∧ gOf (zσ A B S) (A.envAt k g d) 1407 = g 1407 :=
  ⟨gOf_keep ((zEdge_parts he).2.2.2.1 1403 (by decide)), gOf_keep ((zEdge_parts he).2.2.2.1 1407 (by decide))⟩

/-- **`zs` to `zj`, `z4` or `z1`**: the tags' setup. -/
theorem zs_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zs st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 z4 st' ∨ AtE k rt S σ0 T pool wp cell dtpoff sc a m0 z1 st') st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE zs.i zs.S with
  | none => have := zoZs; rw [hw] at this; cases this
  | some lv =>
    have hok := zoZs
    have hlk := zlZs
    rw [hw] at hok hlk
    refine z_walk hp hpre hS (.inl rfl) (fun B hB => ztgt3 (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB)) hA hw hok fun lf hlf B hB hst he hc => ?_
    obtain ⟨e3, e7⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact ⟨fun _ _ _ => trivial, fun st' h => .done _ (.inl ⟨_, h⟩)⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨c1, c2, -⟩ := hcs
      obtain ⟨l9, l10, l11, l12, -⟩ := hls
      have k1 := cz3_true (mem_of_allOf hc c1)
      have k2 := c0_false (mem_of_allOf hc c2)
      simp only [envAt_vars] at k1 k2
      refine ⟨fun _ hb hz => zInv_z4.mpr (zs_z4 (zInv_zs.mp hz) k1 k2 hb (by zev l9) (by zev l10)
        (by zev l11) (by zev l12) e3 e7),
        fun st' h => .done _ (.inr (.inl ⟨_, h⟩))⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨c1, c2, -⟩ := hcs
      obtain ⟨l13, l14, l11, -⟩ := hls
      have k1 := cz3_false (mem_of_allOf hc c1)
      have k2 := c0_false (mem_of_allOf hc c2)
      simp only [envAt_vars] at k1 k2
      refine ⟨fun _ _ hz => zInv_z1.mpr (zs_z1 (zInv_zs.mp hz) k1 k2 (by zev l13) (by zev l14)
        (by zev l11) (zσ_1412 rfl _) e3 e7),
        fun st' h => .done _ (.inr (.inr ⟨_, h⟩))⟩

/-- **`z4` to `zj`, `z1`, or `z4` with fewer slots to do** (1410 less 1409). -/
theorem z4_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) z4 (PE rt σ0 m0 T pool wp cell dtpoff sc a z4.i) g st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 z1 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) z4 (PE rt σ0 m0 T pool wp cell dtpoff sc a z4.i) g' st' ∧
        (g' 1410).toNat - (g' 1409).toNat < (g 1410).toNat - (g 1409).toNat) st := by
  cases hw : run code jumpTargets stopsE z4.i z4.S with
  | none => have := zoZ4; rw [hw] at this; cases this
  | some lv =>
    have hok := zoZ4
    have hlk := zlZ4
    rw [hw] at hok hlk
    have hz4 : Z4 g := by
      obtain ⟨σ1, -, -, -, hx1⟩ := hA.p.2.rt
      rw [xeAt_S (i := z4.i) (by decide) (by decide)] at hx1
      exact zInv_z4.mp hx1.2
    have eb : (z4.envAt k g st.data).base 26 = g 1412 := by
      unfold Env.base
      show (((z4.regions g)[26]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, z4_rs]; rfl
    refine z_walk hp hpre hS (.inr (.inl rfl)) (fun B hB => ztgt3 (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB)) hA hw hok fun lf hlf B hB hst he hc => ?_
    obtain ⟨e3, e7⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact ⟨fun _ _ _ => trivial, fun st' h => .done _ (.inl ⟨_, h⟩)⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_self ..) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨l9, l10, l11, l12, -⟩ := hls
      have k1 := cz4_true (mem_of_allOf hc hcs.1)
      simp only [envAt_vars] at k1
      have h := z4_z4 hz4 k1 (by zev l9) (gOf_keep l10)
        (gOf_keep l11) (by rw [gOf_some l12]; simp only [Sym.eval, eb]) e3 e7
      exact ⟨fun _ _ _ => zInv_z4.mpr h.1, fun st' hB => .done _ (.inr (.inr ⟨_, hB, h.2⟩))⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨c1, c2, -⟩ := hcs
      obtain ⟨l13, l14, l11, -⟩ := hls
      have k1 := cz4_false (mem_of_allOf hc c1)
      have k2 := c11_false (mem_of_allOf hc c2)
      simp only [envAt_vars] at k1 k2
      exact ⟨fun _ hb _ => zInv_z1.mpr (z4_z1 hz4 k1 k2 hb
        (by zev l13) (by zev l14) (by zev l11) (zσ_1412 rfl _) e3 e7),
        fun st' h => .done _ (.inr (.inl ⟨_, h⟩))⟩

/-- **`z1` to `zj`, or `z1` with fewer bytes to do** (1411 less 1414). -/
theorem z1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) z1 (PE rt σ0 m0 T pool wp cell dtpoff sc a z1.i) g st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) z1 (PE rt σ0 m0 T pool wp cell dtpoff sc a z1.i) g' st' ∧
        (g' 1411).toNat - (g' 1414).toNat < (g 1411).toNat - (g 1414).toNat) st := by
  cases hw : run code jumpTargets stopsE z1.i z1.S with
  | none => have := zoZ1; rw [hw] at this; cases this
  | some lv =>
    have hok := zoZ1
    have hlk := zlZ1
    rw [hw] at hok hlk
    have hz1 : Z1 g := by
      obtain ⟨σ1, -, -, -, hx1⟩ := hA.p.2.rt
      rw [xeAt_S (i := z1.i) (by decide) (by decide)] at hx1
      exact zInv_z1.mp hx1.2
    refine z_walk hp hpre hS (.inr (.inr (.inl rfl))) (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB; exact ztgt3 (hB.elim .inl (.inr ∘ .inr)))
      hA hw hok fun lf hlf B hB hst he hc => ?_
    obtain ⟨e3, e7⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact ⟨fun _ _ _ => trivial, fun st' h => .done _ (.inl ⟨_, h⟩)⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_self ..) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨l14, l13, l11, -⟩ := hls
      have k1 := cz1_true (mem_of_allOf hc hcs.1)
      simp only [envAt_vars] at k1
      have h := z1_z1 hz1 k1 (by zev l14) (gOf_keep l13)
        (gOf_keep l11) (zσ_1412 rfl _) e3 e7
      exact ⟨fun _ _ _ => zInv_z1.mpr h.1, fun st' hB => .done _ (.inr ⟨_, hB, h.2⟩)⟩

/-- **The `z1` loop to `zj`**: by the bytes left (1411 less 1414). -/
theorem z1_zj (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 z1 st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj) st := by
  obtain ⟨g, hA⟩ := hA
  induction hn : (g 1411).toNat - (g 1414).toNat using Nat.strong_induction_on generalizing g st with
  | _ n ih =>
    refine (z1_next hp hpre hS hA).bind fun st' h => ?_
    rcases h with h | ⟨g', hB, hlt⟩
    · exact .done _ h
    · exact ih _ (hn ▸ hlt) _ hB rfl

/-- **The `z4` loop to `zj` or `z1`**: by the slots left (1410 less 1409). -/
theorem z4_out (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 z4 st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 z1 st') st := by
  obtain ⟨g, hA⟩ := hA
  induction hn : (g 1410).toNat - (g 1409).toNat using Nat.strong_induction_on generalizing g st with
  | _ n ih =>
    refine (z4_next hp hpre hS hA).bind fun st' h => ?_
    rcases h with h | h | ⟨g', hB, hlt⟩
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)
    · exact ih _ (hn ▸ hlt) _ hB rfl

/-- **The slots' tags cleared** (`zs → zj`): the setup, then the four-at-a-time and the
one-at-a-time loops. -/
theorem zs_zj (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zs st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 zj) st := by
  refine (zs_next hp hpre hS hA).bind fun st' h => ?_
  rcases h with h | h | h
  · exact .done _ h
  · exact (z4_out hp hpre hS h).bind fun st'' h' => h'.elim (.done _) (z1_zj hp hpre hS)
  · exact z1_zj hp hpre hS h

/-! ### The slots' reduction -/

/-- **`j969` to `c975` or the reduction**: `IN_TASK` cleared; with no slot `c975`, else the first
slot (`j969_rd`: the end the count's bytes, `ZS`). -/
theorem j969_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 j969 st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c975 st' ∨
      AtE k rt S σ0 T pool wp cell dtpoff sc a m0 rd st') st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE j969.i j969.S with
  | none => have := zoJ969; rw [hw] at this; cases this
  | some lv =>
    have hok := zoJ969
    have hlk := zlJ969
    rw [hw] at hok hlk
    refine z_walk hp hpre hS (.inr (.inr (.inr (.inl rfl)))) (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      exacts [.inr (.inr (.inr (.inr rfl))), .inr (.inr (.inr (.inl rfl)))]) hA hw hok
      fun lf hlf B hB hst he hc => ?_
    obtain ⟨e3, -⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact ⟨fun _ _ _ => trivial, fun st' h => .done _ (.inl ⟨_, h⟩)⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_self ..) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨l26, l27, -⟩ := hls
      have k1 := c0_false (mem_of_allOf hc hcs.1)
      simp only [envAt_vars] at k1
      exact ⟨fun hzs hb _ => zInv_rd.mpr (j969_rd hzs hb k1 (by zev l26) (by zev l27) (zσ_1429 rfl _) e3),
        fun st' h => .done _ (.inr ⟨_, h⟩)⟩

/-- **`rd` to `c975`, or `rd` with fewer bytes to do** (1427 less 1426). -/
theorem rd_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) rd (PE rt σ0 m0 T pool wp cell dtpoff sc a rd.i) g st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c975 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) rd (PE rt σ0 m0 T pool wp cell dtpoff sc a rd.i) g' st' ∧
        (g' 1427).toNat - (g' 1426).toNat < (g 1427).toNat - (g 1426).toNat) st := by
  cases hw : run code jumpTargets stopsE rd.i rd.S with
  | none => have := zoRd; rw [hw] at this; cases this
  | some lv =>
    have hok := zoRd
    have hlk := zlRd
    rw [hw] at hok hlk
    have hrd : RD g := by
      obtain ⟨σ1, -, -, -, hx1⟩ := hA.p.2.rt
      rw [xeAt_S (i := rd.i) (by decide) (by decide)] at hx1
      exact zInv_rd.mp hx1.2
    refine z_walk hp hpre hS (.inr (.inr (.inr (.inr rfl)))) (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      exacts [.inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr rfl)))]) hA hw hok
      fun lf hlf B hB hst he hc => ?_
    obtain ⟨e3, -⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_self ..) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨l26, l27, -⟩ := hls
      have k1 := cRd_false (mem_of_allOf hc hcs.1)
      simp only [envAt_vars] at k1
      have h := rd_rd hrd k1 (by zev l26) (gOf_keep l27) (zσ_1429 rfl _) e3
      exact ⟨fun _ _ _ => zInv_rd.mpr h.1, fun st' hB => .done _ (.inr ⟨_, hB, h.2⟩)⟩
    · exact ⟨fun _ _ _ => trivial, fun st' h => .done _ (.inl ⟨_, h⟩)⟩

/-- **The reduction to `c975`**: by the bytes left (1427 less 1426). -/
theorem rd_c975 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 rd st) :
    Eventually (step1 Host.exe) (AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c975) st := by
  obtain ⟨g, hA⟩ := hA
  induction hn : (g 1427).toNat - (g 1426).toNat using Nat.strong_induction_on generalizing g st with
  | _ n ih =>
    refine (rd_next hp hpre hS hA).bind fun st' h => ?_
    rcases h with h | ⟨g', hB, hlt⟩
    · exact .done _ h
    · exact ih _ (hn ▸ hlt) _ hB rfl

/-- **From `IN_TASK`'s clearing to the teardown** (`j969 → cutF 8350`): the slots' reduction, then
the slots' block's `free`. -/
theorem j969_out (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {st : MachineState}
    (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 j969 st) :
    Eventually (step1 Host.exe) (fun s => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 (cutF 8350) s ∨ AtStop s)
      st :=
  (j969_next hp hpre hS hA).bind fun _ h => h.elim (c975_next hp hpre hS hSr hfree) fun h =>
    (rd_c975 hp hpre hS h).bind fun _ h => c975_next hp hpre hS hSr hfree h

/-! ### `drain_into_slots` on this thread (`c967`, the call at 8129) -/

omit [Host] in
theorem wJob_c967 : ∀ w ∈ wJob, w ∈ c967.words := by decide

/-- **The job's view at `c967`**: its words in memory (`jobY_words`, the slots at 1407, `T` of them),
the slots' count the workers' `T` (`XS`). With `slot_inline` this is the claim `⟨0, n, w0⟩` the call
at 8129 makes (RDI `1680(%rsp)`, the view's data; RSI `0`; RDX the chunks, 1401), `w0` the
dispatcher's `WORKER_ID` (`PoolReady`, below `T`). -/
theorem c967_view {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c967
      (PE rt σ0 m0 T pool wp cell dtpoff sc a c967.i) g st) :
    (∀ w ∈ (jobY ((c967.envAt k g st.data).base 8) (g 1407) T).words, WordAt st.data.dmem w.1 8 w.2) ∧
      (g 1403).toNat = T := by
  obtain ⟨σ1, -, -, -, hx⟩ := hA.p.2.rt
  rw [xeAt_S0 (i := c967.i) (by decide) (by decide) (by decide)] at hx
  obtain ⟨-, -, -, -, hT, -⟩ := hx
  have h := jobY_words hA wJob_c967
  rw [hT] at h
  exact ⟨h, hT⟩

/-- **The dispatcher's `WORKER_ID` below the workers' count** at a cut of part e, given `PoolReady`'s
bound (`hwid`, its `WORKER_ID` clause's projection). -/
theorem e_workerId {c : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c
      (PE rt σ0 m0 T pool wp cell dtpoff sc a c.i) g st)
    (hwid : ∀ σ sc' d, PoolReady σ T pool wp cell sc' d → ∃ w0, WordAt d cell 8 w0 ∧ w0 < T) :
    ∃ w0, WordAt st.data.dmem cell 8 w0 ∧ w0 < T := by
  obtain ⟨σ1, -, -, ⟨lines, hr, -⟩, -⟩ := hA.p.2.rt
  exact hwid σ1 _ _ hr

end

end

end ProverAsm.Bus.X64.Products.RL.E
