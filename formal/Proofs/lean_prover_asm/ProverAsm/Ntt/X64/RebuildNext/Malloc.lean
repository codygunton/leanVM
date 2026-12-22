module

public import ProverAsm.Ntt.X64.RebuildNext.Scan

/-!
# `next`, x86v3clmul: the call of `malloc`

`malloc_call`: a scan leaf that calls `malloc(8 L)` reaches `alloc` under `PAlloc` (`At2.call` with
`MallocSpec`, `CallEff.of_rtpost`). Before the call the runtime is as at the entry (`Pre`), so the
call's `RtPre` holds at the call; after it, the block is `Handed` from the entry's view (`handed_n`):
its bytes were the runtime's or not data memory, so they are neither on the frame nor on `malloc`'s
stack.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext

@[expose] public section

/-- What a call leaf writes: the frame's locals and return slot, `next`, the iterator's slice. -/
def callLim : List (Nat × Nat × Nat) := [(0, 0, 32), (7, 0, 8), (2, 0, 16)]

theorem unm_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64} (h : (d1.get? a).isNone) :
    (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

section
variable [Kraken.Labels] {c : Call}

/-- `malloc`'s stack below the frame is the bottom of `next`'s. -/
theorem Entry.base_sub (he : Entry c) : c.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 c.n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 80 + c.S := rfl
  have := (rspOf c.m0).isLt
  apply BitVec.eq_of_toNat_eq
  rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

/-- `malloc`'s stack is outer memory. -/
theorem Entry.scratch_out (he : Entry c) {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratch d c.S a) : Out c a := by
  unfold scratch at h
  rw [hd, he.base_sub] at h
  exact .inr h

/-- The slice's bytes are fewer than `2^64`: it is apart from the stack. -/
theorem Entry.slice_lt (he : Entry c) : 8 * c.len < 2 ^ 64 := by
  obtain ⟨hnw, hap⟩ := (he.ro (c.x.ptr, 8 * c.len) (by simp [roRegions])).1
  unfold NoWrap at hnw
  unfold Apart at hap
  omega

/-- **The block from the entry's view**: `malloc` handed it out from `d1`, whose RSP is the frame's
base, with the memory mapped at the entry still mapped. -/
theorem handed_n (he : Entry c) {σ' : RtState} {d1 d2 : MachineData} (hk : Kept c.m0.dmem d1.dmem)
    (hd : rspOf d1 = c.base) {b : BitVec 64} {n : Nat}
    (h : Handed c.S c.σ σ' (fun _ => False) d1 d2 b n) :
    Handed c.n c.σ σ' (fun _ => False) c.m0 d2 b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 80 + c.S := rfl
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨ho, hno, hns⟩ := h.2.2 i hi
  have hheap : Heapish c (b + BitVec.ofNat 64 i) := by
    rcases ho with ho | ho | ho
    · exact .inl ho
    · exact .inr (unm_of_kept hk ho)
    · exact ho.elim
  refine ⟨hheap.elim .inl fun h => .inr (.inl h), hno, fun hsc => ?_⟩
  unfold scratch at hsc
  rw [inRange_iff (by rw [h3]; omega), h3] at hsc
  by_cases hlo : (b + BitVec.ofNat 64 i).toNat < c.base.toNat
  · refine hns ?_
    unfold scratch
    rw [hd, he.base_sub, inRange_iff (by rw [h3]; omega), h3]
    omega
  · exact he.frame_clean.not_heapish' (by omega) (by omega) hheap

end

section
variable [Host] {k : Nat}

/-- **The call of `malloc(8 L)`**: from a scan leaf that calls it, `L` in `len`, `8 L` in `len8`
(RDI), element `0` in `e0`, to `alloc` under `PAlloc`. -/
theorem malloc_call {c : Call} (hmal : MallocSpec c.rt c.S) (he : Entry c) {A : Cut2}
    {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ itRs ++ more) (hAd : A.dirty = [(0, 32, 80)])
    (hborn : A.born = []) (hlab : A.labels = [(gotLabel "malloc", 3)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH A P g st) (hpre : Pre c g st.data)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" 60))
    {e0 len len8 : Sym} (hrdi : S.reg .rdi = some len8) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hlim : writesWithin S callLim = true)
    (hok : callOk2 (σCall e0 len len8) [(.rax, 30)] [] A alloc 6 S callLim [] [] = true)
    (hcovd : (A.dirty ++ callLim ++ []).all
      (covered (σCall e0 len len8) (exOf [(.rax, 30)] []) A alloc) = true)
    {L : Nat} (hL1 : 1 ≤ L) (hLlen : L ≤ c.len) (hrun : c.run = c.x.rest.take L)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 L)
    (hlen8 : len8.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * L))
    (he0 : e0.eval (A.envAt k g st.data) = BitVec.ofNat 64 (c.x.rest.getD 0 0)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k c.m0 frameSize (Out c) Hb alloc (PAlloc c) g' st2) st1 := by
  have hAd' : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 88 := by rw [hAd]; decide
  obtain ⟨h17, h5, h4, h18⟩ := base_ghosts hA hlab (by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hrs]; rfl)
  have hreg := regions_roles hrs h17 h5 h4 h18 hpre.g19 hpre.g20 hpre.g21 hpre.g22 hpre.g23
  have hr : ∀ r (h : r < preRoles.length),
      (A.envAt k g st.data).regions[r]? = some (preRoles[r].addr c) := fun r h => by
    show (A.regions g)[r]? = _
    rw [hreg, List.getElem?_append_left (by simpa using h), List.getElem?_map,
      List.getElem?_eq_getElem h]
    rfl
  have h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 88) := hr 0 (by decide)
  have h2 : (A.envAt k g st.data).regions[2]? = some (c.it, 48) := hr 2 (by decide)
  have h6 : (A.envAt k g st.data).regions[6]? = some (c.x.gp2, 8) := hr 6 (by decide)
  have h7 : (A.envAt k g st.data).regions[7]? = some (c.x.np, 8) := hr 7 (by decide)
  have hlen64 : c.len < 2 ^ 64 := he.iter.2.1.1
  have h8 := he.slice_lt
  -- the words the call's ghosts load
  have hit : ∀ {o v}, o + 8 ≤ 48 → UsizeAt c.m0.dmem (off c.it o) v →
      (A.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 v := fun ho hw =>
    load_of h2 (keep_pre hA hAd' h0 he.it_clean (it_frame he) ho hw)
  have l6 : (A.envAt k g st.data).load 6 0 8 = BitVec.ofNat 64 c.g :=
    load_of h6 (keep_pre hA hAd' h0 he.gp2_clean (Apart.symm' (frame_ro he).2.1)
      (by decide) (usize_off0 he.gp2))
  have l7 : (A.envAt k g st.data).load 7 0 8 = BitVec.ofNat 64 c.next :=
    load_of h7 (keep_pre hA hAd' h0 he.np_clean
      (he.apart_frame (he.rw_off (c.x.np, 8) (by simp [rwRegions])).1) (by decide)
      (usize_off0 he.np))
  have l40 : (A.envAt k g st.data).load 2 40 8 = c.x.rp := by
    rw [hit (by decide) he.iter.2.2.2.2.2.1]; simp
  -- the state at the call
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = c.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 (8 * L) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, hlen8]
  have hown1 : OwnSame c st1.data := own_leaf hA hborn hpre.own hm hlim fun q hq b sz hb => by
    simp only [callLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [h0] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); decide
    · rw [h7] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); decide
    · rw [h2] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); decide
  have hpre1 : RtPre c.rt c.S c.σ st1.data := by
    obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
    have hS : c.n = 80 + c.S := rfl
    refine ⟨⟨?_, ?_, fun i hi => ?_⟩, c.rt.inv_frame c.σ _ _ he.inv hown1, he.liveApart,
      fun p hp => he.scr p ?_⟩
    · rw [hrsp1, r4]; omega
    · rw [hrsp1, r4]; omega
    · rw [hrsp1, he.base_sub]
      exact hk1 _ (he.stack.2.2 i (by omega))
    · unfold scratch at hp ⊢
      rw [hrsp1, he.base_sub] at hp
      unfold InRange at hp ⊢
      omega
  refine Eventually.mono (At2.call hA hm hpc (hmal c.σ) hpre1 rfl (σ := σCall e0 len len8)
    (res := [(.rax, 30)]) (resM := []) (p := 6) (lim := callLim) (clim := []) (cp := [])
    (Rc := fun a => c.σ.own a ∨ scratch st1.data c.S a ∨ (fun _ => False) a ∨
      (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨σ', hpost, halloc⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = gC (σCall e0 len len8) [(.rax, 30)] [] (A.envAt k g st.data)
      st2.data := ⟨_, rfl⟩
  have hv : GOk (σCall e0 len len8) (exOf [(.rax, 30)] []) (A.envAt k g st.data) g' := by
    rw [hg']; exact gC_gok _ _ _ _ _
  rw [← hg']
  have v30 : g' 30 = reg st2.data .rax := by rw [hg']; rfl
  have v32 : g' 32 = BitVec.ofNat 64 L := by rw [hg']; exact hlen
  have hL64 : L < 2 ^ 64 := by omega
  have t32 : (g' 32).toNat = L := by rw [v32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64]
  refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (he.scratch_out hrsp1 h)) (fun a h => h.elim)
      (fun r b n hb i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi))
      (fun r b n hb i hi h => ?_),
    (fun q hq => by cases hq), fresh2_none (by decide), fun q hq => ?_, (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 30)] []) hv hcovd (h.elim id False.elim)), ?_⟩
  · refine hA.outer r b n hb (by simp [hborn]) i hi ?_
    rcases h with h | h | h
    · exact .inl h
    · exact he.scratch_out hrsp1 h
    · exact h.elim
  · simp only [alloc, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      Env.base_eq (b := g' 23) (n := 8) (by rw [regions_alloc rfl]; rfl)]
    show g' 41 = g' 23
    rw [hg']
    show (Sym.load 2 40 8).eval (A.envAt k g st.data) = g 23
    rw [hpre.g23]
    exact l40
  · refine ⟨⟨by rw [t32]; exact hL1, by rw [t32]; exact hLlen, by rw [t32]; exact hrun,
      by rw [hg']; exact hpre.g19, by rw [hg']; exact hpre.g22, by rw [hg']; exact hpre.g23,
      by rw [hg']; exact he0, by rw [hg']; exact l6, ?_, by rw [hg']; exact l7, ?_, ?_⟩, ?_⟩
    · rw [t32, hg']
      show (mkBin .add .W64 len (.load 7 0 8)).eval (A.envAt k g st.data) = _
      rw [eval_mkBin, hlen]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l7]
      rw [BitVec.add_comm, ← BitVec.ofNat_add]
    · rw [t32, hg']
      show (mkAdd64 (.var 19) len8).eval (A.envAt k g st.data) = _
      rw [eval_mkAdd64, hlen8]
      show g 19 + _ = _
      rw [hpre.g19]
    · rw [t32, hg']
      show (mkBin .sub .W64 (.var 24) len).eval (A.envAt k g st.data) = _
      rw [eval_mkBin, hlen]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show g 24 - _ = _
      rw [hpre.g24]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt hL64]
      omega
    · rcases halloc with ⟨h0', -⟩ | ⟨-, hH, -, hlive⟩
      · exact .inl (by rw [v30]; exact h0')
      · refine .inr ⟨σ', hpost.2.1, hpost.2.2.1, fun p hp => ?_, ?_, ?_⟩
        · rcases hpost.2.2.2.2 p hp with h | h | h
          · exact .inl h
          · exact .inr (unm_of_kept hk1 h)
          · exact h.elim
        · rw [t32, v30, hlive, hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        · rw [t32, v30]
          rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hH
          exact handed_n he hk1 hrsp1 hH

end

end

end ProverAsm.Ntt.X64.RebuildNext
