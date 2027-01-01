module

public import ProverAsm.Runtime.X64.Topology.Mount.Fields
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `find_mountpoint`: the fields from the end of a line

`SplitInternal::next_back`, called three times on the split of what is behind the mount point (`An.split`; once the
split is finished `An.splitDone`), gives the options, a field and the file system type. `at594` goes from the first
return to `619`, where the type is `cgroup`, or back to the loop over the lines.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- **The last fields of a line** behind the mount point's end `s4`: the options from behind `e1`, a field, and before
`e2` the type, from `t`. -/
structure Rear (T : List UInt8) (s4 e1 e2 t : Nat) : Prop where
  g1 : T[e1]? = some 32
  k1 : s4 + 1 ≤ e1
  l1 : e1 < T.length
  b1 : Free T 32 (e1 + 1) T.length
  g2 : T[e2]? = some 32
  k2 : s4 + 1 ≤ e2
  l2 : e2 < e1
  b2 : Free T 32 (e2 + 1) e1
  t : (∃ e3, T[e3]? = some 32 ∧ s4 + 1 ≤ e3 ∧ e3 < e2 ∧ Free T 32 (e3 + 1) e2 ∧ t = e3 + 1) ∨
    (Free T 32 (s4 + 1) e2 ∧ t = s4 + 1)

/-- The words behind the calls of `next_back`: the options, `N` bytes from `O` of the text. -/
abbrev exO (w : W) (q : BitVec 64) (s2 s3 O N : Nat) : List (Nat × BitVec 64) :=
  (568, BitVec.ofNat 64 N) :: (560, q + BitVec.ofNat 64 O) :: exS w s2 s3

/-- **The way back** to the next line. -/
abbrev BackTo [Host] {rt : Runtime} (M : MountInfo rt) (S k : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData)
    (σ : RtState) (w : W) (i : Nat) (T : List UInt8) : Prop :=
  ∀ st', st'.pc = Host.addrOf (k + 139) → reg st'.data .rcx = BitVec.ofNat 64 w.P →
    An M S σ0 R m0 8 σ w [] [(.rbx, BitVec.ofNat 64 (w.P + w.C.length))] i T st'.data →
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st'

end

public section

theorem u8 {v : Nat} {c : UInt8} (h : v % 256 = c.toNat) : UInt8.ofNat v = c :=
  UInt8.toNat_inj.mp ((UInt8.toNat_ofNat' ..).trans h)

theorem u8' {v : Nat} {c : UInt8} (h : UInt8.ofNat v = c) : v % 256 = c.toNat := by
  rw [← h]
  exact (UInt8.toNat_ofNat' ..).symm

/-- The bytes of a list in memory. -/
theorem bytesOf_at {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun j h1 h2 ↦ ?_
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h j h2, Option.getD_some]

/-- The bytes of a part of a text. -/
theorem bytesOf_part {d : DataMem} {b : BitVec 64} {T : List UInt8} (h : BytesAt d b T) {a n : Nat}
    (hn : a + n ≤ T.length) : NativeRustcX64.bytesOf d (b + BitVec.ofNat 64 a) n = part T a (a + n) := by
  have hl : (part T a (a + n)).length = n := by
    rw [part, List.length_take, List.length_drop]
    omega
  refine List.ext_getElem (by rw [hl]; simp [NativeRustcX64.bytesOf]) fun j h1 h2 ↦ ?_
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [addr_add, h (a + j) (by omega), Option.getD_some]
  simp only [part, List.getElem_take, List.getElem_drop]

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {i : Nat} {T : List UInt8}
  {ex : List (Nat × BitVec 64)} {rg : List (Reg64 × BitVec 64)} {st : MachineState}

omit [Host] in
/-- `NoSep` in the text. -/
theorem noSep_free {d : DataMem} {b : BitVec 64} (ht : BytesAt d b T) {x : UInt8} {a z : Nat} (hz : z ≤ T.length)
    (h : NoSep d b x a z) : Free T x a z := fun y h1 h2 hy ↦ h y h1 h2 (by
  have hl : y < T.length := by omega
  rw [ht y hl, ← hy, List.getElem?_eq_getElem hl])

/-- **`next_back` on a split that is not finished.** -/
theorem An.split (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {a z : Nat}
    {x g h' : BitVec 64} (h : An M S σ0 R m0 0 σ w (spw (w.p + BitVec.ofNat 64 i) T.length a z (BitVec.ofNat 64 a) x g
        h'
      ++ ex) rg i T st.data) (hsm : Small x g h') (haz : a ≤ z) (hz : z ≤ T.length)
    (hpc : st.pc = Kraken.label! splitBackLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = fb m0 + BitVec.ofNat 64 8) (hks : keptOk (ex ++ core m0 w) = true)
    (hf : freeOf (ex ++ core m0 w) 8 72 = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st' s x' g' h'', st'.pc = Host.addrOf (k + j) →
      An M S σ0 R m0 8 σ w (spw (w.p + BitVec.ofNat 64 i) T.length a s (BitVec.ofNat 64 a) x' g' h'' ++ ex) rg i T
        st'.data → Small x' g' h'' → a ≤ s → s < z → T[s]? = some 32 → Free T 32 (s + 1) z →
      reg st'.data .rax = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (s + 1) →
      reg st'.data .rdx = BitVec.ofNat 64 (z - (s + 1)) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st')
    (last : ∀ st', st'.pc = Host.addrOf (k + j) → An M S σ0 R m0 8 σ w ex rg i T st'.data →
      st'.data.dmem.get? (fb m0 + BitVec.ofNat 64 73) = some 1 → Free T 32 a z →
      reg st'.data .rax = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a →
      reg st'.data .rdx = BitVec.ofNat 64 (z - a) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have ht := h.txt hT
  have hsv : ∀ q ∈ spw (w.p + BitVec.ofNat 64 i) T.length a z (BitVec.ofNat 64 a) x g h',
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦
    h.fm.fr.saved q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq)))
  have hn : ∀ (o v : Nat), (o, BitVec.ofNat 64 v) ∈ spw (w.p + BitVec.ofNat 64 i) T.length a z (BitVec.ofNat 64 a) x g
      h' → v < 2 ^ 64 → WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun o v hq hv ↦ by
    have := hsv _ hq
    rwa [nlit hv] at this
  have hb : ∀ (o : Nat) (v : BitVec 64) (y : Nat) (u : UInt8), (o, v) ∈ spw (w.p + BitVec.ofNat 64 i) T.length a z
      (BitVec.ofNat 64 a) x g h' → y < 8 → v.toNat / 256 ^ y % 256 = u.toNat →
      st.data.dmem.get? (fb m0 + BitVec.ofNat 64 (o + y)) = some u := fun o v y u hq hy hu ↦ by
    have := (hsv _ hq).byte hy
    rwa [addr_add, u8 hu] at this
  have hsp : SplitAt st.data.dmem (fb m0 + BitVec.ofNat 64 8) (w.p + BitVec.ofNat 64 i) T.length a z 32 := by
    have h1 := hsm.x
    have h2 := hsm.g
    have h3 := hsm.h
    constructor <;> rw [addr_add]
    · exact hn 8 a (by simp) (by omega)
    · exact hn 16 z (by simp) (by omega)
    · exact hsv (24, _) (by simp)
    · exact hn 32 T.length (by simp) (by omega)
    · exact hn 40 a (by simp) (by omega)
    · exact hn 48 z (by simp) (by omega)
    · exact hb 56 x 0 32 (by simp) (by decide) (by rw [Nat.pow_zero, Nat.div_one]; exact h1)
    · exact hb 64 g 0 1 (by simp) (by decide) (by rw [Nat.pow_zero, Nat.div_one]; exact h2)
    · exact hb 72 h' 0 1 (by simp) (by decide) (by rw [Nat.pow_zero, Nat.div_one]; show _ = 1; omega)
    · exact hb 72 h' 1 0 (by simp) (by decide) (by rw [Nat.pow_one]; show _ = 0; omega)
  have hpool : ((Kraken.label! splitPool).toBitVec, 16) ∈ topoImageReads := callee_img (by decide +kernel)
  have hap : Apart (fb m0 + BitVec.ofNat 64 8) 72 (Kraken.label! splitPool).toBitVec 16 := by
    have h1 := c.he.img_win h.fm.body.kept hpool (Nat.succ_pos 15)
    refine apart_of_off (Nat.succ_pos 71) (Nat.succ_pos 15) (h.fm.frameRd (o := 8) (n := 72) c.he c.hS' (by decide)).2
      h1.2.2.1 fun y hy hq ↦ ?_
    have hfz : fsz = 656 := rfl
    obtain ⟨r, hr, hq⟩ := inRange_off hq
    refine h1.2.2.2 r hr ?_
    show scratchRet m0 S ((Kraken.label! splitPool).toBitVec + BitVec.ofNat 64 r)
    rw [← hq, addr_add]
    exact frame_scr c.he.stk c.hS' (by omega)
  refine Eventually.bind (stop_apply (c.hD.back (M.with w.fd w.bs) σ (w.p + BitVec.ofNat 64 i) T.length a z 32) hpc.1
    ⟨h.ok c.he c.hS, by rw [hdi]; exact (h.fm.outOk c.he c.hS (by decide) (by decide) (by decide)).1,
      h.fm.blkCb c.he c.hS An.memP hT, haz, hz, fun y hy hq ↦ by
        rw [hdi] at hq
        exact h.off_frame c.he c.hS' (by decide) An.memP (by
          rw [addr_add]
          exact Hrk.inRange_at (h.fm.blkRd An.memP).2 (show i + y < w.cap by omega)) hq, by rw [hdi]; exact hsp,
      h.pool c.he c.hS (l := splitPool) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      by rw [hdi]; exact hap⟩) fun st2 hq ↦ ?_
  rcases hq with ⟨p1, p2, ef, hr⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  rw [hdi] at ef hr
  obtain ⟨h1, h2⟩ := h.callF c.he c.hS hw hT hpc.2 p1 p2 (a := 8) (n := 72) ef (ex' := ex)
    (fun q hq ↦ List.mem_append_right _ hq) hks (by decide) (by decide) hf hg
  rcases hr with ⟨s, l1, l2, r1, r2, r3, r4, sp⟩ | ⟨r1, r2, r3, r4⟩
  · have wd : ∀ (o v : Nat), v < 2 ^ 64 → WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 o) 8 v →
        WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 (8 + o)) 8 (BitVec.ofNat 64 v).toNat := fun o v hv hq ↦ by
      rw [addr_add] at hq
      rwa [nlit hv]
    have bt : ∀ (o y : Nat) (v : BitVec 64) (u : UInt8), WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v.toNat →
        y < 8 → st2.data.dmem.get? (fb m0 + BitVec.ofNat 64 (o + y)) = some u → v.toNat / 256 ^ y % 256 = u.toNat :=
      fun o y v u hv hy hu ↦ u8' (Option.some.inj (by rw [← hu, ← addr_add]; exact (hv.byte hy).symm))
    obtain ⟨x', x1⟩ := h2.fm.anyWord c.he c.hS' (o := 56) (by decide)
    obtain ⟨g', g1⟩ := h2.fm.anyWord c.he c.hS' (o := 64) (by decide)
    obtain ⟨k', k1⟩ := h2.fm.anyWord c.he c.hS' (o := 72) (by decide)
    have x2 := bt 56 0 x' 32 x1 (by decide) (by have := sp.sep; rwa [addr_add] at this)
    have g2 := bt 64 0 g' 1 g1 (by decide) (by have := sp.size; rwa [addr_add] at this)
    have k2 := bt 72 0 k' 1 k1 (by decide) (by have := sp.trail; rwa [addr_add] at this)
    have k3 := bt 72 1 k' 0 k1 (by decide) (by have := sp.going; rwa [addr_add] at this)
    rw [Nat.pow_zero, Nat.div_one] at x2 g2 k2
    rw [Nat.pow_one] at k3
    have k4 : k'.toNat % 65536 = 1 := by
      have e1 : (1 : UInt8).toNat = 1 := rfl
      have e2 : (0 : UInt8).toNat = 0 := rfl
      omega
    have hp24 := sp.ptr
    rw [addr_add] at hp24
    exact cont st2 s x' g' k' h1 (((((((((h2.add k1).add g1).add x1).add (wd 40 s (by omega) sp.back)).add
      (wd 32 a (by omega) sp.front)).add (wd 24 T.length (by omega) sp.len)).add hp24).add
      (wd 8 s (by omega) sp.stop)).add (wd 0 a (by omega) sp.start)) ⟨x2, g2, k4⟩ l1 l2
      ((ht.get (by omega)).symm.trans r1) (noSep_free ht.1 hz r2) r3 r4
  · refine last st2 h1 h2 ?_ (noSep_free ht.1 hz r1) r2 r3
    rwa [addr_add] at r4

/-- **`next_back` on a finished split**: RAX is `0`. -/
theorem An.splitDone (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (h : An M S σ0 R m0 0 σ w ex rg i T st.data)
    (hpc : st.pc = Kraken.label! splitBackLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = fb m0 + BitVec.ofNat 64 8)
    (h73 : st.data.dmem.get? (fb m0 + BitVec.ofNat 64 73) = some 1) (hks : keptOk (ex ++ core m0 w) = true)
    (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → An M S σ0 R m0 8 σ w ex rg i T st'.data → reg st'.data .rax = 0#64 →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine Eventually.bind (stop_apply (c.hD.done (M.with w.fd w.bs) σ) hpc.1 ⟨h.ok c.he c.hS, by
    rw [hdi]; exact (h.fm.outOk c.he c.hS (by decide) (by decide) (by decide)).1, by rw [hdi, addr_add]; exact h73⟩)
    fun st2 hq ↦ ?_
  rcases hq with ⟨p1, p2, ef, hr⟩ | hq
  · obtain ⟨h1, h2⟩ := h.call c.he c.hS hw hT hpc.2 p1 p2 ef hks hg
    exact cont st2 h1 h2 hr
  · exact .done _ (.inr hq)

/-- **`bcmp`** of a part of the text with a string of the image. -/
theorem An.bcmp (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (h : An M S σ0 R m0 0 σ w ex rg i T st.data)
    (hpc : st.pc = Kraken.label! "bcmp" ∧ retOf st.data = Host.addrOf (k + j)) {l : Label} {cs : List UInt8}
    (hl : ((Kraken.label! l).toBitVec, cs.length) ∈ topoImageReads) (hs : (l, cs) ∈ topoStrings) {a : Nat}
    (ha : a + cs.length ≤ T.length) (hdi : reg st.data .rdi = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a)
    (hsi : reg st.data .rsi = (Kraken.label! l).toBitVec) (hdx : reg st.data .rdx = BitVec.ofNat 64 cs.length)
    (hks : keptOk (ex ++ core m0 w) = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → An M S σ0 R m0 8 σ w ex rg i T st'.data →
      ((reg st'.data .rax).setWidth 32 = 0 ↔ part T a (a + cs.length) = cs) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have hn : (reg st.data .rdx).toNat = cs.length := by rw [hdx, nlit (by omega)]
  have hp := h.fm.callPre c.he c.hS
  have c1 := h.cb c.he c.hS hT ha
  have c2 := h.fm.cb c.he c.hS (c.he.img_cb hl)
  have hb : BytesAt st.data.dmem (Kraken.label! l).toBitVec cs :=
    c.he.img_bytes h.fm.body hl (Nat.le_refl _) (c.he.img.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hs)
  refine Eventually.bind (c.hD.bcmp.call_keeps hpc.1 ⟨hp.1.1, by rw [hdi, hn]; exact c1.1, by rw [hsi, hn]; exact c2.1,
    by rw [hdi, hn]; exact c1.2.1, by rw [hsi, hn]; exact c2.2.1⟩ (by call_rule h.fm.fr.df)) fun st2 ⟨⟨p1, p2, r1, r2⟩, hd⟩ ↦ ?_
  have ef := eff_scratch hp r2 (hd.trans h.fm.fr.df)
  have b := h.fm.ret0 c.he c.hS hpc.2 p1 p2 ef (List.Perm.refl _) hks
  obtain ⟨h1, h2⟩ := h.back hw hT b (M.frame _ _ _ _ _ h.rest fun q hq ↦ r2.1 q fun hq' ↦ zone_off_stack hp.1
    (fun _ h ↦ absurd h not_inBlks_nil) (scr_ret hp.1.1 hq') (.inl hq)) (fun _ _ _ _ h ↦ h) hg
  rw [hdi, hsi, hn, bytesOf_part h.text ha, bytesOf_at hb] at r1
  exact cont st2 h1 h2 r1

theorem of_not_f {env : Env} {b : SBool} (h : (SBool.not b).eval env = false) : b.eval env = true := by
  simpa [SBool.eval] using h

/-- `testl %eax, %eax`: the answer of `bcmp`. -/
theorem zero32 {env : Env} {a : Sym} : (SBool.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0)).eval env =
    decide ((a.eval env).setWidth 32 = 0#32) := by
  have h : (((a.eval env).setWidth 32 &&& (a.eval env).setWidth 32).setWidth 64).setWidth 32 =
      (a.eval env).setWidth 32 := by
    rw [BitVec.and_self]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; omega)
  have h' : (SBool.cmp .eq .W32 (.bin .and .W32 a a) (.lit 0)).eval env =
      ((((((a.eval env).setWidth 32 &&& (a.eval env).setWidth 32).setWidth 64).setWidth 32) == (0#64).setWidth 32)) :=
    rfl
  rw [h', h, Bool.eq_iff_iff]
  simp

/-- `testb %al, %al`. -/
theorem zero8 {env : Env} {a : Sym} : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env =
    decide ((a.eval env).setWidth 8 = 0#8) := by
  have h : (((a.eval env).setWidth 8 &&& (a.eval env).setWidth 8).setWidth 64).setWidth 8 =
      (a.eval env).setWidth 8 := by
    rw [BitVec.and_self]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; omega)
  have h' : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env =
      ((((((a.eval env).setWidth 8 &&& (a.eval env).setWidth 8).setWidth 64).setWidth 8) == (0#64).setWidth 8)) := rfl
  rw [h', h, Bool.eq_iff_iff]
  simp

/-- `testq %rax, %rax`, on `0`. -/
theorem rax0 {env : Env} (h : env.regs .rax = 0#64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env ≠ false := fun h1 ↦ ne64 h1 h

/-- The second call, on a finished split: the line is dropped. -/
theorem finish (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (h : An M S σ0 R m0 0 σ w [] [] i T st.data)
    (hpc : st.pc = Kraken.label! splitBackLabel ∧ retOf st.data = Host.addrOf (k + 600))
    (hdi : reg st.data .rdi = fb m0 + BitVec.ofNat 64 8)
    (h73 : st.data.dmem.get? (fb m0 + BitVec.ofNat 64 73) = some 1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st :=
  An.splitDone c hw hT (j := 600) h hpc hdi h73 rfl rfl fun st1 p1 h1 r1 ↦
    Fm.step0 (j := 604) c.hp w600 c.he c.hS' h1.fm p1 rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun _ l ↦ (h1.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc,
        fun _ l ↦ absurd l.hc.1 (rax0 r1), trivial⟩

/-- **The first call of `next_back` on a finished split**, at the end of a line of four spaces. -/
theorem at594' (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (h : An M S σ0 R m0 0 σ w [] [] i T st.data)
    (hpc : st.pc = Kraken.label! splitBackLabel ∧ retOf st.data = Host.addrOf (k + 594))
    (hdi : reg st.data .rdi = fb m0 + BitVec.ofNat 64 8)
    (h73 : st.data.dmem.get? (fb m0 + BitVec.ofNat 64 73) = some 1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st :=
  An.splitDone c hw hT (j := 594) h hpc hdi h73 rfl rfl fun st1 p1 h1 r1 ↦
    Fm.step0 (j := 600) c.hp w594 c.he c.hS' h1.fm p1 rfl [(0, 0, 8), (0, 560, 576)] (by decide +kernel) rfl
      (fun _ h ↦ h) rfl
      ⟨fun _ l ↦ (h1.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc,
        fun _ l ↦ (of_ne l.hc.1 r1).elim, trivial⟩

/-- **From `594`**: the options at RAX and RDX, the split of the rest on the frame. -/
theorem at594 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {s2 s3 s4 : Nat}
    {x g h' : BitVec 64} (h : An M S σ0 R m0 0 σ w (spw (w.p + BitVec.ofNat 64 i) T.length (s4 + 1) T.length
      (BitVec.ofNat 64 (s4 + 1)) x g h' ++ exS w s2 s3) (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st.data)
    (hsm : Small x g h') (h4 : s4 < T.length)
    (hpc : st.pc = Kraken.label! splitBackLabel ∧ retOf st.data = Host.addrOf (k + 594))
    (hdi : reg st.data .rdi = fb m0 + BitVec.ofNat 64 8) (back : BackTo M S k σ0 R m0 σ w i T)
    (cont : ∀ st' e1 e2 t, st'.pc = Host.addrOf (k + 612) → Rear T s4 e1 e2 t →
      An M S σ0 R m0 8 σ w (exO w (w.p + BitVec.ofNat 64 i) s2 s3 (e1 + 1) (T.length - (e1 + 1)))
        (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st'.data →
      ((reg st'.data .rax).setWidth 32 = 0 → part T t e2 = [99, 103, 114, 111, 117, 112]) →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  refine An.split c hw hT (ex := exS w s2 s3) (j := 594) h hsm (by omega) (Nat.le_refl _) hpc hdi rfl rfl rfl
    (fun st1 e1 x1 g1 k1 p1 h1 sm1 l1 m1 t1 f1 r1 r2 ↦ ?_) fun st1 p1 h1 b1 f1 r1 r2 ↦ ?_
  · refine Fm.step0 (ex' := (spw (w.p + BitVec.ofNat 64 i) T.length (s4 + 1) e1 (BitVec.ofNat 64 (s4 + 1)) x1 g1 k1 ++
      exS w s2 s3) ++ core m0 w) (j := 600) c.hp w594 c.he c.hS' h1.fm p1 rfl [(0, 0, 8), (0, 560, 576)]
      (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st2 l ↦ (h1.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc,
        fun st2 l ↦ ?_, trivial⟩
    have h2 := (((h1.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h).add (l.word 560 (.reg .rax) (by decide) rfl r1)).add
      (l.word 568 (.reg .rdx) (by decide) rfl r2)).sub (ex' := spw (w.p + BitVec.ofNat 64 i) T.length (s4 + 1) e1
        (BitVec.ofNat 64 (s4 + 1)) x1 g1 k1 ++ exO w (w.p + BitVec.ofNat 64 i) s2 s3 (e1 + 1) (T.length - (e1 + 1)))
      (fun q hq ↦ by
        simp only [spw, exS, exO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      fun _ h ↦ h
    refine An.split c hw hT (j := 600) h2 sm1 l1 (by omega) l.pc ((l.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz +
        8) rfl 8))
      rfl rfl rfl (fun st3 e2 x2 g2 k2 p3 h3 sm2 l2 m2 t2 f2 r3 r4 ↦ ?_) fun st3 p3 h3 b3 f3 r3 r4 ↦ ?_
    · refine Fm.step0 (j := 604) c.hp w600 c.he c.hS' h3.fm p3 rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ⟨fun st4 l4 ↦ (h3.leaf hw hT l4 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l4.pc,
          fun st4 l4 ↦ ?_, trivial⟩
      have h4' := h3.leaf hw hT l4 (d := 0) rfl rfl rfl fun _ h ↦ h
      -- The type is from `t` to `e2`.
      have fin : ∀ st5 t, st5.pc = Host.addrOf (k + 604) →
          An M S σ0 R m0 8 σ w (exO w (w.p + BitVec.ofNat 64 i) s2 s3 (e1 + 1) (T.length - (e1 + 1)))
            (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st5.data →
          reg st5.data .rax = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 t →
          reg st5.data .rdx = BitVec.ofNat 64 (e2 - t) → t ≤ e2 → Rear T s4 e1 e2 t →
          Eventually (step1 Host.exe) (Goal rt S σ0 m0) st5 := fun st5 t p5 h5 r5 r6 lt hr ↦ by
        refine Fm.stepS (j := 612) c.hp w604 c.he c.hS' h5.fm (h5.fm.rt_slot c.he (by simp [runtimeSyms])) p5 rfl
          [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st6 l6 ↦ (h5.leaf hw hT l6 (d := 8) (rg' := [])
              rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l6.pc,
            fun st6 l6 ↦ ?_, fun st6 l6 ↦ ?_, trivial⟩
        · exact back st6 l6.pc ((l6.hm.regs .rcx _ rfl).trans (h5.load (by simp)))
            ((h5.leaf hw hT l6 (d := 8) (rg' := [(.rbx, _)]) rfl rfl rfl (by simp)).sub (fun _ h ↦ nomatch h)
              fun _ h ↦ h)
        · have h6 : e2 - t = 6 := by
            have h7 := of_decide_eq_true (eq64.symm.trans (of_not_f l6.hc.1))
            exact ofNat_inj' (r6.symm.trans h7) (by omega) (by decide)
          refine (h5.leaf hw hT l6 (d := 0) rfl rfl rfl fun _ h ↦ h).bcmp c hw hT (j := 612) l6.pc
            (l := ".Lanon.d74135bdccc798679365a46b1d65ca28.477") (cs := [99, 103, 114, 111, 117, 112])
            (callee_img (by decide +kernel)) (by decide +kernel) (a := t)
            (by have := hr.l1; have := hr.l2; show t + 6 ≤ _; omega)
            ((l6.hm.regs .rdi _ rfl).trans r5) (l6.hm.regs .rsi _ rfl) (l6.hm.regs .rdx _ rfl) rfl rfl
            fun st7 p7 h7 h8 ↦ cont st7 e1 e2 t p7 hr h7 fun h9 ↦ ?_
          have h10 := h8.mp h9
          rwa [show t + ([99, 103, 114, 111, 117, 112] : List UInt8).length = e2 from by show t + 6 = e2; omega] at h10
      refine An.split c hw hT (j := 604) h4' sm2 l2 (by omega) l4.pc
        ((l4.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 8)) rfl rfl rfl
        (fun st5 e3 x3 g3 k3 p5 h5 _ l5 m5 t5 f5 r5 r6 ↦ ?_) fun st5 p5 h5 _ f5 r5 r6 ↦ ?_
      · exact fin st5 (e3 + 1) p5 (h5.sub (fun q hq ↦ List.mem_append_left _ (List.mem_append_right _ hq)) fun _ h ↦ h)
          r5 r6 (by omega) ⟨t1, l1, m1, f1, t2, l2, m2, f2, .inl ⟨e3, t5, l5, m5, f5, rfl⟩⟩
      · exact fin st5 (s4 + 1) p5 h5 r5 r6 l2 ⟨t1, l1, m1, f1, t2, l2, m2, f2, .inr ⟨f5, rfl⟩⟩
    · -- The split finished at the second part.
      refine Fm.step0 (j := 604) c.hp w600 c.he c.hS' h3.fm p3 rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ⟨fun st4 l4 ↦ (h3.leaf hw hT l4 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l4.pc,
          fun st4 l4 ↦ ?_, trivial⟩
      refine An.splitDone c hw hT (j := 604) (h3.leaf hw hT l4 (d := 0) rfl rfl rfl fun _ h ↦ h) l4.pc
        ((l4.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 8))
        ((l4.frb c.he c.hS' [(0, 0, 8)] (by decide +kernel) (o := 73) (n := 1) (j := 0)
          (by decide) (by decide) (by decide +kernel)).trans b3) rfl rfl fun st5 p5 h5 r5 ↦ ?_
      refine Fm.stepS (j := 612) c.hp w604 c.he c.hS' h5.fm (h5.fm.rt_slot c.he (by simp [runtimeSyms])) p5 rfl
        [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ⟨fun st6 l6 ↦ (h5.leaf hw hT l6 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l6.pc,
          fun st6 l6 ↦ absurd l6.hc.2.1 (rax0 r5), fun st6 l6 ↦ absurd l6.hc.2.1 (rax0 r5), trivial⟩
  · -- The split finished at the first part.
    refine Fm.step0 (j := 600) c.hp w594 c.he c.hS' h1.fm p1 rfl [(0, 0, 8), (0, 560, 576)]
      (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st2 l ↦ (h1.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc,
        fun st2 l ↦ ?_, trivial⟩
    exact finish c hw hT ((h1.leaf hw hT l (d := 0) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).sub (fun _
        h ↦ nomatch h)
      fun _ h ↦ h) l.pc
      ((l.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 8))
      ((l.frb c.he c.hS' [(0, 0, 8), (0, 560, 576)] (by decide +kernel) (o := 73)
        (n := 1) (j := 0) (by decide) (by decide) (by decide +kernel)).trans b1)

end

end

end ProverAsm.Runtime.Topo.Mount
