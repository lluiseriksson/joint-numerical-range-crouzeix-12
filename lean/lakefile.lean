import Lake
open Lake DSL

package «joint_nr» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «JointNR» where