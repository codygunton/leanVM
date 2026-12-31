module

public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.Value
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount0
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount0
public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount1
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The two constant mount points of a cgroup v1 `cpu` hierarchy

`quota_v1` calls three functions through a table to find the mount point. The first two, closures of std, return a
constant string (`/sys/fs/cgroup/cpu`, `/sys/fs/cgroup/cpu,cpuacct`) with the path they are given. Both are nine
directives without a branch or a call: `mount_const` proves them from their walk's leaf, and is the pattern for a
function that only writes its result.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The first closure, and its string. -/
def mount0Label : Label :=
  "_RNvYNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v10INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtNtBe_4path4PathEE9call_onceBe_"
def mount0Str : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.131"

/-- The second closure, and its string. -/
def mount1Label : Label :=
  "_RNvYNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v1s_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtNtBe_4path4PathEE9call_onceBe_"
def mount1Str : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.132"

/-- **A closure at `f` that returns the constant string of `n` bytes at `s`** (RDI the result, RSI and RDX a path): the
result's 40 bytes are `-1` (a borrowed string), the string, its length and the path, and RAX is RDI. -/
def MountConstSpec [Host] (f s : Label) (n : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! f) (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 40)
    (fun m m' ↦ Eff rt S σ σ (InRange (reg m .rdi) 40) [] [] m m' ∧ reg m' .rax = reg m .rdi ∧
      WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧
      WordAt m'.dmem (reg m .rdi + 8#64) 8 (Kraken.label! s).toBitVec.toNat ∧
      WordAt m'.dmem (reg m .rdi + 16#64) 8 n ∧ WordAt m'.dmem (reg m .rdi + 24#64) 8 (reg m .rsi).toNat ∧
      WordAt m'.dmem (reg m .rdi + 32#64) 8 (reg m .rdx).toNat)

/-- The entry. Regions: `0` the return address, `1` the result. -/
def entryS : SState := init [8, 40] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

/-- What the code writes, the newest first. -/
def writes (s : Label) (n : Nat) : List Write :=
  [⟨1, 32, 8, .reg .rdx⟩, ⟨1, 24, 8, .reg .rsi⟩, ⟨1, 16, 8, .lit n⟩, ⟨1, 8, 8, .label s⟩,
    ⟨1, 0, 8, .lit 18446744073709551615⟩]

end

set_option Elab.async false

sym_walk wConst0 := run ProverX64V3Clmul.Runtime.CgroupMount0.code
  ProverX64V3Clmul.Runtime.CgroupMount0.jumpTargets [] 0 entryS
sym_walk wConst1 := run ProverX64V3Clmul.Runtime.CgroupMount1.code
  ProverX64V3Clmul.Runtime.CgroupMount1.jumpTargets [] 0 entryS

public section

/-- **A function whose walk is one path that writes the result** meets `MountConstSpec`. -/
theorem mount_const [Host] {code : List Directive} {jt : List (Nat × Nat)} {k n : Nat} {f s : Label} {S' : SState}
    (hp : NativeRustcX64.Placed code k) (hf : Kraken.label! f = Host.addrOf (k + 0))
    (hw : run code jt [] 0 entryS = some [⟨[], S', .ret (.load 0 0 8)⟩]) (hmem : S'.mem = writes s n)
    (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hrax : S'.reg .rax = some (.ptr 1 0))
    (hsaved : ∀ r, calleeSaved r = true → S'.reg r = some (.reg r)) (hn : n < 2 ^ 64) {rt : Runtime} {S : Nat} :
    MountConstSpec f s n rt S := by
  rintro σ m0 ⟨hok, hout⟩
  rw [hf]
  have hpre := hok.1.1
  have h1 := hpre.1.1
  have h2 := hpre.1.2.1
  have ho := hout.1.2.1
  have hra : ∀ i < 8, scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi ↦ stackOk_mapped hpre.1 (hra i hi)
  have hap : Apart (rspOf m0) 8 (reg m0 .rdi) 40 := apart_of_off (by decide) (by decide) h2 ho fun i hi hin ↦ by
    obtain ⟨j, hj, hp⟩ := inRange_off hin
    exact (hout.1.2.2 j hj).2 (hp ▸ hra i hi)
  have hwf : (Env.ofMachine m0 [(rspOf m0, 8), (reg m0 .rdi, 40)] (fun _ ↦ 0) 0).WFRo :=
    wfRo_split [(rspOf m0, 8), (reg m0 .rdi, 40)] [] rfl rfl
      (fun r hr ↦ by
        rw [List.append_nil] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hmap, h2⟩
        · exact ⟨hout.1.1, ho⟩)
      (.cons (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; exact hap) (List.pairwise_singleton _ _))
      fun _ _ _ hr ↦ nomatch hr
  have hm0 : Match (Env.ofMachine m0 [(rspOf m0, 8), (reg m0 .rdi, 40)] (fun _ ↦ 0) 0) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      (aliases := []) trivial
  refine walk_run hp hw hwf (fun lf hlf ↦ ?_) rfl hm0 [(1, 0, 40)] (fun lf hlf ↦ ?_) fun lf hlf st h hk hs ↦ ?_ <;>
    rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · show writesWithin S' [(1, 0, 40)] = true
    unfold writesWithin
    rw [hmem]
    rfl
  obtain ⟨hm, -, hpc⟩ := h
  have hB : Body rt σ [] (fun p ↦ scratch m0 S p ∨ InRange (reg m0 .rdi) 40 p) σ.live m0 σ [] st.data :=
    (Body.start hpre (List.Perm.refl _)).write (WrOk.of hok hout fun _ _ ↦ not_inBlks_nil) hk hs
      fun p ⟨q, hq, b, sz, hb, h3, h4⟩ ↦ .inl (.inr (by
        rw [List.mem_singleton] at hq
        subst hq
        cases hb
        rw [Sym.inRange_iff ho]
        simp only at h3 h4
        omega))
  have wd : ∀ (o : Nat) (v : Sym), o + 8 ≤ 40 → (∀ i < 8, findWrite 1 (o + i) (writes s n) = some (v, i)) →
      WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8
        (v.eval (Env.ofMachine m0 [(rspOf m0, 8), (reg m0 .rdi, 40)] (fun _ ↦ 0) 0)).toNat := fun o v ho hw ↦
    word_written hm (b := reg m0 .rdi) (sz := 40) rfl ho (by rw [hmem]; exact hw)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have fw : ∀ (j : Nat) (v : Sym) (o : Nat), (writes s n)[j]? = some ⟨1, o, 8, v⟩ → o = 32 - 8 * j → j < 5 →
      ∀ i < 8, findWrite 1 (o + i) (writes s n) = some (v, i) := fun j v o hj hoj hj5 i hi ↦ by
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    all_goals
      subst hoj
      cases hj
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals rfl
  refine .done _ ⟨?_, hm.regs .rsp _ hrsp, ?_, (hm.regs .rax _ hrax).trans (BitVec.add_zero _), ?_, ?_, ?_, ?_, ?_⟩
  · refine (show st.pc = Int64.ofBitVec _ from hpc).trans ?_
    rw [show (Sym.load 0 0 8).eval _ = _ from load_word (BitVec.add_zero _) (wordAt_ret hmap), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact Int64.ofBitVec_toBitVec _
  · exact hB.eff (List.Perm.refl _) (List.Perm.refl _) (fun _ h ↦ h) (fun r hr ↦ hm.regs r _ (hsaved r hr))
      (hm.df.trans hok.1.2.1)
  · have h := wd 0 _ (by decide) (fw 4 _ 0 rfl rfl (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  · exact wd 8 _ (by decide) (fw 3 _ 8 rfl rfl (by decide))
  · have h := wd 16 _ (by decide) (fw 2 _ 16 rfl rfl (by decide))
    rwa [show ((Sym.lit n).eval (Env.ofMachine m0 [(rspOf m0, 8), (reg m0 .rdi, 40)] (fun _ ↦ 0) 0)).toNat = n from by
      show (BitVec.ofNat 64 n).toNat = n
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]] at h
  · exact wd 24 _ (by decide) (fw 1 _ 24 rfl rfl (by decide))
  · exact wd 32 _ (by decide) (fw 0 _ 32 rfl rfl (by decide))

/-- **The first closure meets its contract.** -/
theorem mount0_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.CgroupMount0.code k) {rt : Runtime}
    {S : Nat} : MountConstSpec mount0Label mount0Str 18 rt S :=
  mount_const hp (hp.label (j := 0) rfl) wConst0 rfl rfl rfl
    (fun r hr ↦ by cases r <;> first | (cases hr; done) | rfl) (by decide)

/-- **The second closure meets its contract.** -/
theorem mount1_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.CgroupMount1.code k) {rt : Runtime}
    {S : Nat} : MountConstSpec mount1Label mount1Str 26 rt S :=
  mount_const hp (hp.label (j := 0) rfl) wConst1 rfl rfl rfl
    (fun r hr ↦ by cases r <;> first | (cases hr; done) | rfl) (by decide)

#guard_axioms mount0_spec
#guard_axioms mount1_spec

end

end ProverAsm.Runtime.Topo.Mount
